import CapLayers
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

scoped instance planeHaar : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def e₁ : Pt := (1,0)
def e₂ : Pt := (0,1)

def diff (v : Pt) (f : Pt → ℝ) (x : Pt) := fderiv ℝ f x v

structure Test (f : Pt → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  cpt : HasCompactSupport f

variable {f g : Pt → ℝ}

theorem Test.differentiable (h : Test f) : Differentiable ℝ f :=
  h.smooth.differentiable (by simp)

theorem Test.integrable (h : Test f) : Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.cpt

theorem Test.plus (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, hf.cpt.add hg.cpt⟩

theorem Test.times (hf : Test f) (hg : Test g) : Test (fun x => f x * g x) :=
  ⟨hf.smooth.mul hg.smooth, hf.cpt.mul_right⟩

theorem Test.pair (hf : Test f) (hg : Test g) : Integrable (fun x => f x * g x) :=
  (hf.times hg).integrable

theorem Test.partialD (h : Test f) (v : Pt) : Test (diff v f) := by
  let A : (Pt →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change Test (A ∘ fderiv ℝ f)
  exact ⟨A.contDiff.comp (h.smooth.fderiv_right (m := ∞) (by simp)),
    (h.cpt.fderiv ℝ).comp_left (map_zero A)⟩

theorem Test.diff_formula (h : Test f) (v w x : Pt) :
    diff v (diff w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h' := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  unfold diff
  rw [h'.fderiv]
  simp

theorem Test.mixed (h : Test f) (v w : Pt) :
    diff v (diff w f) = diff w (diff v f) := by
  ext x
  rw [h.diff_formula,h.diff_formula]
  exact h.smooth.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) v w

theorem by_parts (hf : Test f) (hg : Test g) (v : Pt) :
    (∫ x, f x * diff v g x) = -∫ x, diff v f x * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
    ((hf.partialD v).pair hg) (hf.pair (hg.partialD v)) (hf.pair hg)
    hf.differentiable hg.differentiable

theorem swap_cross (hf : Test f) (hg : Test g) :
    (∫ x, diff e₁ f x * diff e₂ g x) = ∫ x, diff e₂ f x * diff e₁ g x := by
  have h₁ := by_parts hf (hg.partialD e₂) e₁
  have h₂ := by_parts hf (hg.partialD e₁) e₂
  rw [hg.mixed e₁ e₂] at h₁
  exact neg_injective (h₁.symm.trans h₂)

def divergence (f g : Pt → ℝ) (x : Pt) := diff e₁ f x + diff e₂ g x

def density (f g : Pt → ℝ) (x : Pt) :=
  diff e₁ f x ^ 2 + diff e₂ f x ^ 2 + diff e₁ g x ^ 2 + diff e₂ g x ^ 2

/-- Two integrations by parts suffice for the L² estimate on curl-free tests. -/
theorem gradient_sq (hf : Test f) (hg : Test g) (h : diff e₂ f = diff e₁ g) :
    (∫ x, density f g x) = ∫ x, divergence f g x ^ 2 := by
  have hc := swap_cross hf hg
  have ha := hf.partialD e₁
  have hb := hg.partialD e₁
  have hd := hg.partialD e₂
  rw [h] at hc
  unfold density divergence
  simp only [h,add_sq]
  simp only [pow_two]
  simp_rw [mul_assoc (2:ℝ)]
  erw [integral_add (((ha.pair ha).add (hb.pair hb)).add (hb.pair hb)) (hd.pair hd),
      integral_add ((ha.pair ha).add (hb.pair hb)) (hb.pair hb),
      integral_add (ha.pair ha) (hb.pair hb),
      integral_add ((ha.pair ha).add ((ha.pair hd).const_mul 2)) (hd.pair hd),
      integral_add (ha.pair ha) ((ha.pair hd).const_mul 2),integral_const_mul,hc]
  ring

end Smooth

end PlanarLJ.Cap
