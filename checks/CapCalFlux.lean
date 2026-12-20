import CapCalTransfer
import CapCalMin
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {F : Pt → Pt → Pt} {κ : ℝ}
  {a b v : Pt} {φ ψ : Pt → ℝ}

def totalRate (F : Pt → Pt → Pt) (φ : Pt → ℝ) (q x : Pt) :=
  rate F φ e₁ q x + rate F φ e₂ q x

def functional (F : Pt → Pt → Pt) (z : Pt → Pt) (φ : Pt → ℝ) :=
  ∫ x, totalRate F φ (z x) x

def cost (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (a b v x : Pt) :=
  weight I c κ a b v x + weight I c κ a b (perp v) x

private theorem frame_identity (D : Pt →L[ℝ] ℝ) (L : Pt →L[ℝ] Pt)
    (u : Pt) (w : ℝ) (hv : unit v) :
    D v * dot v u + w * dot v (L v) +
    (D (perp v) * dot (perp v) u + w * dot (perp v) (L (perp v))) =
    D e₁ * dot e₁ u + w * dot e₁ (L e₁) +
    (D e₂ * dot e₂ u + w * dot e₂ (L e₂)) := by
  have he (t : Pt) : t = t.1 • e₁+t.2 • e₂ := by ext <;> simp [e₁,e₂]
  have hd (t : Pt) : D t = t.1 * D e₁ + t.2 * D e₂ := by
    conv_lhs => rw [he t,map_add,map_smul,map_smul]
    rfl
  have hl (t : Pt) : L t = t.1 • L e₁ + t.2 • L e₂ := by
    conv_lhs => rw [he t,map_add,map_smul,map_smul]
  rw [hd v,hl v,hd (perp v),hl (perp v)]
  simp only [unit,norm2,dot,perp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,e₁,e₂] at hv ⊢
  linear_combination (D (1,0)*u.1 + D (0,1)*u.2 +
    w*((L (1,0)).1+(L (0,1)).2)) * hv

theorem rotate (hv : unit v) (F : Pt → Pt → Pt) (φ : Pt → ℝ) (q x : Pt) :
    rate F φ v q x + rate F φ (perp v) q x = totalRate F φ q x :=
  frame_identity (fderiv ℝ φ x) (fderiv ℝ (F q) x) (F q x) (φ x) hv

theorem totalRate_eq (F : Pt → Pt → Pt) (φ : Pt → ℝ) (q x : Pt) :
    totalRate F φ q x = φ x * div F q x +
      diff e₁ φ x * (F q x).1 + diff e₂ φ x * (F q x).2 := by
  unfold totalRate rate div coord
  simp only [e₁,e₂,dot]
  ring

private theorem rate_plus (hφ : Test φ) (hψ : Test ψ) (F : Pt → Pt → Pt) (v q x : Pt) :
    rate F (fun y => φ y + ψ y) v q x = rate F φ v q x + rate F ψ v q x := by
  have he := ((hφ.differentiable x).hasFDerivAt.add (hψ.differentiable x).hasFDerivAt).fderiv
  unfold rate diff
  erw [he,ContinuousLinearMap.add_apply]
  ring

namespace Family

theorem total_int (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hφ : Test φ) :
    Integrable (fun x => totalRate F φ (z x) x) :=
  (H.directional_limit hb hs hz hφ first_unit).1.add
    (H.directional_limit hb hs hz hφ second_unit).1

theorem additive (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) : AddTests (functional F z) := by
  intro φ ψ hφ hψ
  rw [functional,functional,functional,← integral_add (H.total_int hb hs hz hφ)
    (H.total_int hb hs hz hψ)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [totalRate,rate_plus hφ hψ]
  ring

private theorem weight_measurable (I : Interface G) (c : Pt → ℝ) (κ : ℝ)
    (a b v : Pt) : Measurable (weight I c κ a b v) := by
  have ha := G.a.measurable
  have hb := G.b.measurable
  have hc := G.c.measurable
  have hd := G.d.measurable
  have hx := I.x.measurable
  have hy := I.y.measurable
  unfold weight along px py
  fun_prop

variable [IsFiniteMeasure μ]

theorem dominates (H : Family S.c κ F) (hB : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (ha : unit a) (hb : unit b) (hv : unit v) :
    Dominates μ (functional F z) (cost I S.c κ a b v) := by
  have hi := weight_integrable hz S.c κ a b v
  have hj := weight_integrable hz S.c κ a b (perp v)
  refine ⟨(weight_measurable I _ _ _ _ _).add (weight_measurable I _ _ _ _ _),
    hi.add hj,?_,?_⟩
  · intro x
    have hk := H.nonneg
    have hp := price_pos hB hs a hv
    have hq := price_pos hB hs a (unit_perp hv)
    unfold cost weight
    positivity
  intro φ hφ h₀
  have ht := add_le_add (H.directional hB hs hz hφ h₀ ha hb hv)
    (H.directional hB hs hz hφ h₀ ha hb (unit_perp hv))
  rw [← integral_add (H.directional_limit hB hs hz hφ hv).1
      (H.directional_limit hB hs hz hφ (unit_perp hv)).1,
    ← integral_add (weighted_int hi hφ) (weighted_int hj hφ)] at ht
  simpa only [rotate hv,← mul_add,functional,cost] using ht

end Family

end PlanarLJ.Cap.Calibration
