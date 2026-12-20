import CapPushRiesz
import CapPushCurl
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ContDiff
open Smooth CompactlySupported

namespace Riesz

def smoothSpace : Submodule ℝ C_c(Pt,ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : Pt → ℝ)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Pt => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (f : Pt → ℝ) at hf
    change ContDiff ℝ ∞ (g : Pt → ℝ) at hg
    exact hf.add hg
  smul_mem' := by
    intro r f hf
    change ContDiff ℝ ∞ (f : Pt → ℝ) at hf
    exact hf.const_smul r

def bundle {f : Pt → ℝ} (hf : Test f) : smoothSpace :=
  ⟨⟨⟨f,hf.smooth.continuous⟩,hf.cpt⟩,hf.smooth⟩

theorem test (f : smoothSpace) : Test f.val :=
  ⟨f.property,f.val.hasCompactSupport⟩

private theorem test_prod {f z : Pt → ℝ} (hf : Test f) (hz : Integrable z) :
    Integrable (fun x => z x * f x) := by
  simp_rw [mul_comm (z _)]
  exact hz.bdd_mul hf.integrable.aestronglyMeasurable
    (hf.cpt.exists_bound_of_continuous hf.smooth.continuous)

variable {u : Pt → ℝ} {z : Pt → Pt} {K : Set Pt} {C : ℝ}

def derivative (hu : Integrable u) (v : Pt) : smoothSpace →ₗ[ℝ] ℝ where
  toFun f := dual u (diff v f.val)
  map_add' := by
    intro f g
    change dual u (diff v ((f.val : Pt → ℝ) + g.val)) = _
    unfold dual diff
    simp_rw [fun x => fderiv_add ((test f).differentiable x) ((test g).differentiable x),
      ContinuousLinearMap.add_apply,mul_add]
    exact integral_add (test_prod ((test f).partialD v) hu) (test_prod ((test g).partialD v) hu)
  map_smul' := by
    intro r f
    change dual u (diff v (r • (f.val : Pt → ℝ))) = _
    unfold dual diff
    simp_rw [fun x => fderiv_const_smul ((test f).differentiable x) r,
      ContinuousLinearMap.smul_apply,RingHom.id_apply,smul_eq_mul,mul_left_comm (u _) r]
    exact integral_const_mul _ _

theorem derivative_bound (hu : Integrable u) (hv : Variation u C)
    (f : smoothSpace) (R : ℝ) (hr : ∀ x, |f.val x| ≤ R) :
    |derivative hu e₁ f| ≤ C*R ∧ |derivative hu e₂ f| ≤ C*R := by
  have ht : Test (0 : Pt → ℝ) := ⟨contDiff_const,HasCompactSupport.zero⟩
  have h₁ := hv _ _ (test f) ht R (by intro x; simpa using hr x)
  have h₂ := hv _ _ ht (test f) R (by intro x; simpa using hr x)
  have hz (v : Pt) : diff v (0 : Pt → ℝ) = 0 := by ext; simp [diff]
  rw [show divergence f.val 0 = diff e₁ f.val by ext; simp [divergence,hz]] at h₁
  rw [show divergence 0 f.val = diff e₂ f.val by ext; simp [divergence,hz]] at h₂
  exact ⟨h₁,h₂⟩

end Riesz
end PlanarLJ.Cap.Push
