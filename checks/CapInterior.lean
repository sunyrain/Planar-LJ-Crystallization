import CapLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {J : KernelData B} {Y : ℕ → Layer} {V : Measure Pt}

def act (Z : Layer) (χ : Cut) (f : Pt → ℝ) :=
  vsum Z.X fun x => χ.f (Z.point x) ^ 2 * f x

/-- Both site assignments include the mesh factor. The probes are dual
tests for variation, with no assumed convergence of the energy measures. -/
structure Circulation (J : KernelData B) (Y : ℕ → Layer) (V : Measure Pt) where
  m : ℕ → Pt → ℝ
  j : ℕ → Pt → Pt
  price : ∀ᶠ n in atTop, ∀ x ∈ (Y n).X,
    0 ≤ m n x ∧ norm2 (j n x) ≤ (52/9 * m n x)^2
  assigned : ∀ χ : Cut, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    act (Y n) χ (m n) ≤ (Y n).rest J χ + δ
  probe : ∀ χ : Cut, ∀ r : ℝ, r < ∫ z, (χ.f z)^2 ∂V →
    ∃ (F : Pt → Pt) (b : ℝ), Continuous F ∧ (∀ z, norm2 (F z) ≤ 1) ∧ r ≤ b ∧
      Tendsto (fun n => act (Y n) χ (fun x => dot (F ((Y n).point x)) (j n x))) atTop (𝓝 b)

private theorem on_compact [IsFiniteMeasure V] {A : Set Pt}
    (hk : IsCompact A) {χ : Cut} (h : ∀ z ∈ A, χ.f z = 1) :
    V.real A ≤ ∫ z, (χ.f z)^2 ∂V := by
  have hl : LipschitzWith ⟨χ.L,χ.nonneg⟩ χ.f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact χ.lip x y
  have hi : Integrable (fun z => χ.f z ^ 2) V := by
    apply (integrable_const (μ := V) (1:ℝ)).mono' (hl.continuous.pow 2).aestronglyMeasurable
    filter_upwards with z
    obtain ⟨ha,hb⟩ := χ.range z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have ht := integral_mono (((integrable_const (μ := V) (1:ℝ))).indicator hk.measurableSet) hi
    (by
      intro z
      by_cases hz : z ∈ A
      · simp [hz,h z hz]
      · simp [hz,sq_nonneg])
  simpa [integral_indicator_const _ hk.measurableSet] using ht

private theorem dot_price {u j : Pt} {m : ℝ}
    (hu : norm2 u ≤ 1) (hm : 0 ≤ m) (hj : norm2 j ≤ (52/9 * m)^2) :
    9/52 * dot u j ≤ m := by
  have hj0 : 0 ≤ norm2 j := by unfold norm2 dot; nlinarith
  have hd : dot u j ^ 2 ≤ norm2 j := by
    have he : dot u j ^ 2 + (u.1*j.2-u.2*j.1)^2 = norm2 u * norm2 j := by
      unfold norm2 dot
      ring
    linarith only [he,sq_nonneg (u.1*j.2-u.2*j.1),mul_le_mul_of_nonneg_right hu hj0]
  nlinarith only [hd,hj,hm]

theorem circulation_floor [IsFiniteMeasure V] (H : Circulation J Y V)
    {A : Set Pt} (hk : IsCompact A) (χ : Cut) (h : ∀ x ∈ A, χ.f x = 1)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, 9/52 * V.real A ≤ (Y n).rest J χ + δ := by
  obtain ⟨F,b,_,hf,hb,ht⟩ := H.probe χ (V.real A - δ)
    ((sub_lt_self _ hd).trans_le (on_compact hk h))
  filter_upwards [H.price,H.assigned χ (δ/2) (by positivity),
    ht.eventually (lt_mem_nhds (sub_lt_self _ hd))] with n hn hm hj
  have hle : 9/52 * act (Y n) χ (fun x => dot (F ((Y n).point x)) (H.j n x)) ≤
      act (Y n) χ (H.m n) := by
    unfold act
    rw [← sum_mul]
    apply sumCompare
    intro x hx
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (dot_price (hf _) (hn x hx).1 (hn x hx).2) (sq_nonneg _)
  linarith only [hle,hm,hj,hb,hd]

end PlanarLJ.Cap
