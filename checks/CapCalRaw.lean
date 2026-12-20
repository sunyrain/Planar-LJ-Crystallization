import CapCal
import CapKnotBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

/-- A rough calibration before spatial convolution. -/
structure Raw (c : Pt → ℝ) (κ : ℝ) (F : Pt → Pt → Pt) : Prop where
  nonneg : 0 ≤ κ
  zero : ∀ x, F origin x = origin
  measurable : Measurable (Function.uncurry F)
  body : ∀ q, unit q → ∀ x, wulff c (Rim.axes (Trace.root q) (F q x))
  lip : ∀ p q, unit p → unit q → ∀ x,
    √(norm2 (F p x - F q x)) ≤ κ * √(norm2 (p-q))

def Weak (T : Pt → Pt) (g : Pt → ℝ) :=
  ∀ w : Pt → ℝ, Test w → (∀ x, 0 ≤ w x) →
    (∫ x, w x * g x) ≤ -(∫ x, diff e₁ w x * (T x).1 + diff e₂ w x * (T x).2)

/-- The hypothesis on transport maps is independent of the BV data.
The source may be any bounded measurable set of positive area. -/
def Supplies (S : Surface ℝ) :=
  ∀ E : Set Pt, Knothe.Source E → ∀ τ : ℝ, 0 < τ → S.A = τ^2 * volume.real E →
    ∃ (κ : ℝ) (F : Pt → Pt → Pt), κ < 9/52 ∧ Raw S.c κ F ∧
      ∀ q, unit q → ∀ w : Pt → ℝ, Test w → (∀ x, 0 ≤ w x) →
        2*τ*(∫ x in E, w x) ≤ -(∫ x, diff e₁ w x * (F q x).1 + diff e₂ w x * (F q x).2)

def mollify (n : ℕ) (T : Pt → Pt) (x : Pt) : Pt :=
  (Push.Chain.avg n (Prod.fst ∘ T) x, Push.Chain.avg n (Prod.snd ∘ T) x)

def regularize (n : ℕ) (F : Pt → Pt → Pt) (q : Pt) := mollify n (F q)

def divergence (T : Pt → Pt) (x : Pt) :=
  (fderiv ℝ T x e₁).1 + (fderiv ℝ T x e₂).2

structure BoundedMap (T : Pt → Pt) (C : ℝ) : Prop where
  measurable : Measurable T
  bound : ∀ x, ‖T x‖ ≤ C

variable {B : Bulk ℝ} {S : Surface ℝ} {F : Pt → Pt → Pt} {T : Pt → Pt}
  {κ C : ℝ} {q : Pt}

theorem BoundedMap.first (h : BoundedMap T C) (x : Pt) : ‖(T x).1‖ ≤ C :=
  (norm_fst_le _).trans (h.bound x)

theorem BoundedMap.second (h : BoundedMap T C) (x : Pt) : ‖(T x).2‖ ≤ C :=
  (norm_snd_le _).trans (h.bound x)

theorem BoundedMap.nonneg (h : BoundedMap T C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.bound 0)

theorem BoundedMap.local_fst (h : BoundedMap T C) : LocallyIntegrable (Prod.fst ∘ T) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have hi : IntegrableOn (fun _ => C) K := integrableOn_const hk.measure_lt_top.ne
  exact hi.mono' h.measurable.fst.aestronglyMeasurable (Eventually.of_forall h.first)

theorem BoundedMap.local_snd (h : BoundedMap T C) : LocallyIntegrable (Prod.snd ∘ T) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  have hi : IntegrableOn (fun _ => C) K := integrableOn_const hk.measure_lt_top.ne
  exact hi.mono' h.measurable.snd.aestronglyMeasurable (Eventually.of_forall h.second)

theorem norm_le_euclidean (x : Pt) : ‖x‖ ≤ √(norm2 x) := by
  apply Real.le_sqrt_of_sq_le
  rw [← dist_zero_right]
  simpa only [d2,csub,Prod.fst_zero,Prod.snd_zero,sub_zero] using (Rim.d2_sup x 0).1

theorem Raw.bounded (H : Raw S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hq : unit q) : BoundedMap (F q) 2 := by
  refine ⟨H.measurable.comp measurable_prodMk_left,fun x => ?_⟩
  have h : norm2 (Rim.axes (Trace.root q) (F q x)) = norm2 (F q x) := by
    simpa only [d2,csub,origin,Rim.axes,norm2,dot,cross,mul_zero,zero_mul,sub_zero,
      add_zero] using Rim.axes_d2 (Trace.root_unit q) (F q x) origin
  apply (norm_le_euclidean _).trans
  rw [← h]
  exact (wulff_cap hb hs.1 (H.body _ hq x)).le.trans (by norm_num)

theorem Raw.regularize_measurable (H : Raw S.c κ F) (n : ℕ) :
    Measurable (Function.uncurry (regularize n F)) := by
  let U := fun z : (Pt × Pt) × Pt => F z.1.1 z.2
  let V := fun z : (Pt × Pt) × Pt => kernel n (z.1.2 - z.2)
  have hu : Measurable U := H.measurable.comp (measurable_fst.fst.prodMk measurable_snd)
  have hv : Measurable V := (kernel_test n).smooth.continuous.measurable.comp
    (measurable_fst.snd.sub measurable_snd)
  exact (hu.fst.mul hv).stronglyMeasurable.integral_prod_right'.measurable.prodMk
    (hu.snd.mul hv).stronglyMeasurable.integral_prod_right'.measurable

end PlanarLJ.Cap.Calibration
