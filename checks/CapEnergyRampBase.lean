import CapLayers
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical


variable {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {P : Measure Pt} [IsFiniteMeasure P]

namespace Ramp

def clip (s : ℝ) := max s 0 - max (s-1) 0

theorem clip_zero {s : ℝ} (hs : s ≤ 0) : clip s = 0 := by
  rw [clip,max_eq_right hs,max_eq_right (by linarith : s - 1 ≤ 0),sub_zero]

theorem clip_one {s : ℝ} (hs : 1 ≤ s) : clip s = 1 := by
  rw [clip,max_eq_left (by linarith : 0 ≤ s),max_eq_left (by linarith : 0 ≤ s - 1)]
  ring

theorem clip_id {s : ℝ} (hl : 0 ≤ s) (hu : s ≤ 1) : clip s = s := by
  rw [clip,max_eq_left hl,max_eq_right (by linarith : s - 1 ≤ 0),sub_zero]

theorem clip_range (s : ℝ) : clip s ∈ Set.Icc (0:ℝ) 1 := by
  rcases le_total s 0 with hs|hs
  · simp [clip_zero hs]
  rcases le_total s 1 with ht|ht
  · exact (clip_id hs ht).symm ▸ (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs,ht⟩)
  simp [clip_one ht]

def clipped (f : Pt → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x-f y| ≤ L * dist x y) : Cut where
  f x := clip (f x)
  L := 2*L
  nonneg := by positivity
  range _ := clip_range _
  lip x y := by
    rw [clip,clip,sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    have ha := abs_max_sub_max_le_abs (f x-1) (f y-1) 0
    rw [sub_sub_sub_cancel_right] at ha
    linarith only [ha,abs_max_sub_max_le_abs (f x) (f y) 0,hf x y]

def slice (χ : Cut) (k i : ℕ) : Cut :=
  clipped (fun x => k*χ.f x - (i:ℝ))
    (mul_nonneg (Nat.cast_nonneg k) χ.nonneg) (by
      intro x y
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg k),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (χ.lip x y) (Nat.cast_nonneg k))

theorem add_clips (s : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, clip (s-i) = max s 0 - max (s-k) 0 := by
  simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,sub_zero,← sub_sub,clip] using
    (Finset.sum_range_sub' (fun i : ℕ => max (s-i) 0) k)

/-- The splitting is an identity, even though individual site energies can be negative. -/
theorem split (Z : Layer) (B : Bulk ℝ) (χ : Cut) (k : ℕ) :
    ∑ i ∈ Finset.range k, Z.testEnergy B (slice χ k i).f = k * Z.testEnergy B χ.f := by
  have hsum (x : Pt) : ∑ i ∈ Finset.range k, (slice χ k i).f x = k*χ.f x := by
    have hl := mul_nonneg (Nat.cast_nonneg k) (χ.range x).1
    have hu := mul_le_mul_of_nonneg_left (χ.range x).2 (Nat.cast_nonneg k)
    change ∑ i ∈ Finset.range k, clip (k * χ.f x - (i:ℝ)) = _
    rw [add_clips,max_eq_left hl,max_eq_right (by linarith : (k:ℝ)*χ.f x - k ≤ 0),sub_zero]
  simp only [Layer.testEnergy,vsum_finset Z.sep.1]
  rw [← Finset.mul_sum,Finset.sum_comm,mul_left_comm (k:ℝ) Z.ε,Finset.mul_sum (a := (k:ℝ))]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul,hsum,mul_assoc]

def domain (B : Bulk ℝ) := Metric.closedBall (origin : Pt) (capC B + editsLimit B)

theorem compact_domain (B : Bulk ℝ) : IsCompact (domain B) :=
  isCompact_closedBall _ _

theorem confined (hy : Confined B h Y e) :
    ∀ᶠ j in atTop, ∀ x ∈ (Y j).X, (Y j).point x ∈ domain B := by
  filter_upwards [hy.control] with j hj
  exact hj.2.2.2.2

theorem continuous (χ : Cut) : Continuous χ.f := by
  have h : LipschitzWith ⟨χ.L,χ.nonneg⟩ χ.f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact χ.lip x y
  exact h.continuous

theorem integrable (P : Measure Pt) [IsFiniteMeasure P] (χ : Cut) : Integrable χ.f P := by
  apply (integrable_const (μ := P) (1:ℝ)).mono' (continuous χ).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (χ.range x).1]
    exact (χ.range x).2

def level (B : Bulk ℝ) (χ : Cut) (k i : ℕ) :=
  domain B ∩ {x | (i:ℝ) ≤ k * χ.f x}

theorem compact_level (B : Bulk ℝ) (χ : Cut) (k i : ℕ) : IsCompact (level B χ k i) :=
  (compact_domain _).inter_right
    (isClosed_le continuous_const (continuous_const.mul (continuous χ)))

theorem mass (P : Measure Pt) [IsFiniteMeasure P] (B : Bulk ℝ) (χ : Cut) (k : ℕ) :
    ∑ i ∈ Finset.range k, P.real (level B χ k i) ≤
      k * (∫ x, χ.f x ∂P) + P.real Set.univ := by
  let g (i : ℕ) := (level B χ k i).indicator (1 : Pt → ℝ)
  have hi (i : ℕ) : Integrable (g i) P :=
    (integrable_const (μ := P) (1:ℝ)).indicator (compact_level B χ k i).measurableSet
  have ht (i : ℕ) : (∫ x, g i x ∂P) = P.real (level B χ k i) :=
    integral_indicator_one (compact_level B χ k i).measurableSet
  have hb : ∫ x, (k:ℝ) * χ.f x + 1 ∂P = k * (∫ x, χ.f x ∂P) + P.real Set.univ := by
    rw [integral_add ((integrable P χ).const_mul _) (integrable_const _),
      integral_const_mul,integral_const,smul_eq_mul,mul_one]
  simp_rw [← ht]
  rw [← integral_finset_sum _ (fun i _ => hi i),← hb]
  apply integral_mono (integrable_finset_sum _ (fun i _ => hi i))
    (((integrable P χ).const_mul _).add (integrable_const _))
  intro x
  refine le_trans (b := ∑ i ∈ Finset.range k, clip (k * χ.f x + 1 - (i:ℝ))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    dsimp only [g]
    by_cases hx : x ∈ level B χ k i
    · have hv : (i:ℝ) ≤ k * χ.f x := hx.2
      rw [Set.indicator_of_mem hx,Pi.one_apply,clip_one (by linarith)]
    rw [Set.indicator_of_notMem hx]
    exact (clip_range _).1
  rw [add_clips,max_eq_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (χ.range x).1)
    zero_le_one)]
  exact sub_le_self _ (le_max_right _ _)

end Ramp

end PlanarLJ.Cap.Count
