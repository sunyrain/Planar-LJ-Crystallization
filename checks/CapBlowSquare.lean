import CapWindowArea
import CapBlowStep
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push.Chain
open Smooth

namespace Blow

variable {n p x : Pt} {r s : ℝ}

/-- A sup-norm square cut by a plane at signed distance `s`. -/
def upper (p n : Pt) (r s : ℝ) : Set Pt :=
  Metric.closedBall p r ∩ {x | s ≤ dot n (x-p)}

theorem upper_sub : upper p n r s ⊆ Metric.closedBall p r := Set.inter_subset_left

theorem upper_meas : MeasurableSet (upper p n r s) := by
  refine measurableSet_closedBall.inter (isClosed_le continuous_const ?_).measurableSet
  unfold dot
  fun_prop

theorem dot_neg (n x : Pt) : dot (-n) x = -dot n x := by simp [dot]; ring

/-- Reflection through the centre exchanges the two closed halves.
The possible overlap only strengthens the lower bound. -/
theorem half_area (n p : Pt) (hr : 0 ≤ r) : 2*r^2 ≤ volume.real (upper p n r 0) := by
  let A := upper p n r 0
  let B := (fun x => p+p-x) ⁻¹' A
  have hvol : volume.real B = volume.real A := by
    unfold Measure.real
    exact congrArg ENNReal.toReal ((Measure.measurePreserving_sub_left volume (p+p)).measure_preimage
      upper_meas.nullMeasurableSet)
  have he : Metric.closedBall p r = A ∪ B := by
    ext x
    have hx : p+p-x-p = -(x-p) := by abel
    have hm : dot n (-(x-p)) = -dot n (x-p) := by simp [dot]; ring
    simp only [A,B,upper,Set.mem_union,Set.mem_preimage,Set.mem_inter_iff,Set.mem_setOf_eq,
      Metric.mem_closedBall,dist_eq_norm,hx,norm_neg,hm]
    constructor
    · intro h
      rcases le_total 0 (dot n (x-p)) with h'|h'
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨h,neg_nonneg.mpr h'⟩
    exact fun h => h.elim And.left And.left
  have hu := measureReal_union_le (μ := volume) A B
  rw [← he,Window.square_area p hr,hvol] at hu
  change 2*r^2 ≤ volume.real A
  linarith only [hu]

private theorem det_coord (hn : unit n) : |LinearMap.det (coord n)| = 1 := by
  have he : (coord n).comp (coord n) = LinearMap.id := LinearMap.ext (coord_sq hn)
  have hd := LinearMap.det_comp (coord n) (coord n)
  rw [he,LinearMap.det_id] at hd
  have hm : |LinearMap.det (coord n)|^2 = 1 := by rw [sq_abs,pow_two,← hd]
  nlinarith [abs_nonneg (LinearMap.det (coord n))]

private theorem snd_eq (n x p : Pt) :
    (coord n x).2 - (coord n p).2 = dot n (x-p) := by simp [coord_apply,dot]; ring

private theorem coord_bound (hn : unit n) (hr : 0 ≤ r)
    (hx : x ∈ Metric.closedBall p r) :
    |(coord n x).1 - (coord n p).1| ≤ 2*r ∧ |dot n (x-p)| ≤ 2*r := by
  have hh : dist (coord n x) (coord n p) ≤ 2*r := by
    refine le_of_sq_le_sq ((Rim.d2_sup _ _).1.trans ?_) (by positivity)
    rw [coord_metric hn]
    nlinarith only [(Rim.d2_sup x p).2,pow_le_pow_left₀ dist_nonneg
      (Metric.mem_closedBall.mp hx) 2,sq_nonneg r]
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,snd_eq] at hh
  exact max_le_iff.mp hh

theorem ordered (hn : unit n) (hs : 0 ≤ s) :
    ∀ x ∈ upper p n r (2*s), ∀ y ∈ Metric.closedBall p s, 0 ≤ dot n (x-y) := by
  intro x hx y hy
  have h := (le_abs_self _).trans (coord_bound hn hs hy).2
  rw [show dot n (x-y) = dot n (x-p) - dot n (y-p) by simp [dot]; ring]
  exact sub_nonneg.mpr (h.trans hx.2)

/-- The part removed by a cut at distance `2*s` fits into a rectangle
of side lengths `4*r` and `2*s` in the orthogonal frame of `n`. -/
theorem strip_area (p : Pt) (hn : unit n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume.real (upper p n r 0 \ upper p n r (2*s)) ≤ 8*r*s := by
  let T := upper p n r 0 \ upper p n r (2*s)
  let R := Set.Icc ((coord n p).1-2*r) ((coord n p).1+2*r) ×ˢ
    Set.Icc (coord n p).2 ((coord n p).2+2*s)
  have hsub : coord n '' T ⊆ R := by
    rintro _ ⟨x,hx,rfl⟩
    have h₁ := abs_le.mp (coord_bound hn hr hx.1.1).1
    have h₂ : 0 ≤ (coord n x).2 - (coord n p).2 := by rw [snd_eq]; exact hx.1.2
    have h₃ : (coord n x).2 - (coord n p).2 < 2*s := by
      rw [snd_eq]
      exact lt_of_not_ge fun h => hx.2 ⟨hx.1.1,h⟩
    exact ⟨⟨by linarith only [h₁],by linarith only [h₁]⟩,
      ⟨by linarith only [h₂],by linarith only [h₃]⟩⟩
  have he : volume.real (coord n '' T) = volume.real T := by
    simp only [measureReal_def,Measure.addHaar_image_linearMap,det_coord hn,
      ENNReal.ofReal_one,one_mul]
  have hf : volume R ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  change volume.real T ≤ _
  rw [← he]
  refine (measureReal_mono hsub hf).trans ?_
  change (volume.prod volume).real (_ ×ˢ _) ≤ _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith),
    Real.volume_real_Icc_of_le (by linarith)]
  exact le_of_eq (by ring)

end Blow
end PlanarLJ.Cap.Push.Chain
