import CapCalSupply
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

/-- A scalar label cutoff. No derivative with respect to the label
will be used in the composition. -/
structure Mixer (w : Pt → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  measurable : Measurable w
  range : ∀ q, w q ∈ Set.Icc (0:ℝ) 1
  lip : ∀ p q, |w p-w q| ≤ L * √(norm2 (p-q))

def combine (w : Pt → ℝ) (F J : Pt → Pt → Pt) (q x : Pt) :=
  w q • F q x + (1-w q) • J q x

variable {B : Bulk ℝ} {S : Surface ℝ} {κ η L : ℝ} {F J : Pt → Pt → Pt} {w : Pt → ℝ}

private theorem euclidean_le (u : Pt) : √(norm2 u) ≤ 2*‖u‖ := by
  apply (norm_bound first_unit u).trans
  have h₁ := norm_fst_le u
  have h₂ := norm_snd_le u
  simp only [Real.norm_eq_abs] at h₁ h₂
  simpa [perp,e₁,dot,two_mul] using add_le_add h₁ h₂

theorem Raw.combine_lip (H : Raw S.c κ F) (U : Raw S.c η J)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hw : Mixer w L)
    {p q : Pt} (hp : unit p) (hq : unit q) (x : Pt) :
    √(norm2 (combine w F J p x - combine w F J q x)) ≤
      (2*(κ+η+4*L)) * √(norm2 (p-q)) := by
  let r := √(norm2 (p-q))
  have h₁ : ‖w p • (F p x-F q x)‖ ≤ κ*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw.range p).2).trans
      ((norm_le_euclidean _).trans (H.lip p q hp hq x))
  have h₂ : ‖(1-w p) • (J p x-J q x)‖ ≤ η*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hw.range _).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hw.range p).1)).trans
      ((norm_le_euclidean _).trans (U.lip p q hp hq x))
  have h₃ : ‖(w p-w q) • (F q x-J q x)‖ ≤ L*r*4 := by
    rw [norm_smul,Real.norm_eq_abs]
    have hn : ‖F q x-J q x‖ ≤ 4 :=
      (norm_sub_le _ _).trans ((add_le_add ((H.bounded hb hs hq).bound x)
        ((U.bounded hb hs hq).bound x)).trans_eq (by norm_num))
    exact mul_le_mul (hw.lip _ _) hn (norm_nonneg _) (mul_nonneg hw.nonneg (Real.sqrt_nonneg _))
  have he : combine w F J p x - combine w F J q x =
      w p • (F p x-F q x) + (1-w p) • (J p x-J q x) + (w p-w q) • (F q x-J q x) := by
    unfold combine
    module
  apply (euclidean_le _).trans
  rw [he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq (by unfold r; ring))

theorem Raw.combine (H : Raw S.c κ F) (U : Raw S.c η J)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hw : Mixer w L) :
    Raw S.c (2*(κ+η+4*L)) (Calibration.combine w F J) := by
  have h₁ := H.nonneg
  have h₂ := U.nonneg
  have h₃ := hw.nonneg
  refine ⟨by positivity,?_,?_,?_,fun _ _ hp hq x => H.combine_lip U hb hs hw hp hq x⟩
  · intro x
    rw [Calibration.combine,H.zero,U.zero,show origin = (0:Pt) from rfl]
    simp
  · have hm : Measurable (fun y : Pt × Pt => w y.1) := hw.measurable.comp measurable_fst
    exact (hm.smul H.measurable).add ((measurable_const.sub hm).smul U.measurable)
  intro q hq x v hv
  have h₄ := mul_le_mul_of_nonneg_left (H.body q hq x v hv) (hw.range q).1
  have h₅ := mul_le_mul_of_nonneg_left (U.body q hq x v hv) (sub_nonneg.mpr (hw.range q).2)
  simp only [Calibration.combine,Rim.axes,dot,cross,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₄ h₅ ⊢
  linarith only [h₄,h₅]

variable {T : Pt → Pt} {C : ℝ} {φ f g : Pt → ℝ}

theorem BoundedMap.test_int (H : BoundedMap T C) (hφ : Test φ) :
    Integrable (fun y => diff e₁ φ y * (T y).1 + diff e₂ φ y * (T y).2) := by
  have hx := (hφ.partialD e₁).integrable.bdd_mul
    H.measurable.fst.aestronglyMeasurable ⟨C,H.first⟩
  have hy := (hφ.partialD e₂).integrable.bdd_mul
    H.measurable.snd.aestronglyMeasurable ⟨C,H.second⟩
  simp_rw [mul_comm (diff _ _ _)]
  exact hx.add hy

theorem Raw.combine_average (H : Raw S.c κ F) (U : Raw S.c η J)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hw : Mixer w L) {q : Pt}
    (hq : unit q) (hf : Weak (F q) f) (hg : Weak (J q) g) (n : ℕ) (x : Pt) :
    w q * Push.Chain.avg n f x + (1-w q) * Push.Chain.avg n g x ≤
      div (regularize n (Calibration.combine w F J)) q x := by
  have h₁ := H.bounded hb hs hq
  have h₂ := U.bounded hb hs hq
  have h₃ := (H.combine U hb hs hw).bounded hb hs hq
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf.average h₁ n x) (hw.range q).1)
    (mul_le_mul_of_nonneg_left (hg.average h₂ n x) (sub_nonneg.mpr (hw.range q).2))).trans_eq
  change _ = divergence (mollify n (Calibration.combine w F J q)) x
  rw [h₁.divergence_eq,h₂.divergence_eq,h₃.divergence_eq,mul_neg,mul_neg,← neg_add,
    ← integral_const_mul,← integral_const_mul (1-w q),
    ← integral_add ((h₁.test_int (kernelAt_test n x)).const_mul _)
      ((h₂.test_int (kernelAt_test n x)).const_mul _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [Calibration.combine,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}

private theorem cutoff_bounded (hz : Continuum.Field B I) (hm : Measurable w)
    (hr : ∀ q, w q ∈ Set.Icc (0:ℝ) 1) :
    Bounded (fun x => solid z x * w (z x)) := by
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  have hi := (bounded_parts hp hz.integrable).2.2
  have hw (q : Pt) : |w q| ≤ 1 := (abs_of_nonneg (hr q).1).trans_le (hr q).2
  constructor
  · have hh := hm.comp_aemeasurable hz.integrable.aemeasurable
    simp_rw [mul_comm (solid z _)]
    exact hi.integrable.bdd_mul hh.aestronglyMeasurable
      ⟨1,fun x => by rw [Real.norm_eq_abs]; exact hw _⟩
  filter_upwards [hi.unit] with x hx
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw _)).trans hx

/-- Blend two calibrations in the label variable. When the interior
cost vanishes, the penalty for the slope of this cutoff disappears. -/
theorem Raw.combine_lower [IsFiniteMeasure μ] (H : Raw S.c κ F) (U : Raw S.c η J)
    (hb : B.correct) (hs : S.correct B Real.sqrt) (hz : Continuum.Field B I)
    (ht : Trace.insideCost I = 0) (hw : Mixer w L) (hi : Integrable f) (hj : Integrable g)
    (hf : ∀ q, unit q → Weak (F q) f) (hg : ∀ q, unit q → Weak (J q) g) :
    (∫ x, (solid z x * w (z x)) * f x) + (∫ x, (solid z x * (1-w (z x))) * g x) ≤
      Trace.outsideCost S.c I := by
  have ha := cutoff_bounded hz hw.measurable hw.range
  have h₁ : Measurable (fun q => 1-w q) := measurable_const.sub hw.measurable
  have hc := cutoff_bounded hz h₁ fun q => ⟨sub_nonneg.mpr (hw.range q).2,
    sub_le_self _ (hw.range q).1⟩
  apply le_of_tendsto' ((average_test_limit ha hi).add (average_test_limit hc hj))
  intro n
  have hc' := (H.combine U hb hs hw).family hb hs n
  have hu := hc'.upper hb hs hz
  rw [ht,mul_zero,add_zero] at hu
  apply le_trans _ hu
  rw [← integral_add (weighted_average_int ha hi n) (weighted_average_int hc hj n)]
  apply integral_mono_ae ((weighted_average_int ha hi n).add (weighted_average_int hc hj n))
    (hc'.integrable hb hs hz)
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  filter_upwards [hp.values] with x hx
  simp only [Pi.add_apply]
  rcases hx.1 with h|h
  · rw [solid,h,div,hc'.origin_zero]
    norm_num [origin,norm2,dot]
  rw [show solid z x = 1 from h,one_mul,one_mul]
  exact H.combine_average U hb hs hw h (hf _ h) (hg _ h) n x

end PlanarLJ.Cap.Calibration
