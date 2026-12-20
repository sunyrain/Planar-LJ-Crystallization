import CapWeak
import CapArea
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Stokes

open Set

variable {a b c : Pt} {f : Pt → ℝ}

/-- Normalized line integral, invariant under reversing the edge. -/
def edgeAvg (f : Pt → ℝ) (a b : Pt) : ℝ :=
  ∫ t in (0:ℝ)..1, f (a + t • (b-a))

theorem edgeAvg_rev (f : Pt → ℝ) (a b : Pt) : edgeAvg f b a = edgeAvg f a b := by
  have he (t : ℝ) : b + (1-t) • (a-b) = a + t • (b-a) := by
    ext <;> simp <;> ring
  simpa only [he,sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
      (fun t => f (b + t • (a-b))) 1).symm

theorem edgeAvg_bound {R : ℝ} (hf : ∀ x, |f x| ≤ R) (a b : Pt) :
    |edgeAvg f a b| ≤ R := by
  unfold edgeAvg
  rw [← Real.norm_eq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t => f (a + t • (b-a)))
    (C := R) (fun _ _ => by rw [Real.norm_eq_abs]; exact hf _)

private theorem square_measurable : MeasurableSet halfSquare :=
  (isOpen_lt continuous_const continuous_fst).measurableSet.inter
    ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_const).measurableSet)

private theorem slice_integral (hf : Continuous f) :
    (∫ x in halfSquare, f x) =
      ∫ t in Ioo (0:ℝ) 1, ∫ s in Ioo 0 t, f (s,t) := by
  have hi : IntegrableOn f halfSquare := by
    apply (hf.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))).mono_set
    intro x hx
    exact ⟨⟨hx.1.le, (hx.2.1.trans hx.2.2).le⟩, (hx.1.trans hx.2.1).le, hx.2.2.le⟩
  rw [← integral_indicator square_measurable]
  change (∫ x, halfSquare.indicator f x ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ (hi.integrable_indicator square_measurable),
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem h,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with s
    have he : (s,t) ∈ halfSquare ↔ s ∈ Ioo (0:ℝ) t :=
      ⟨fun hs => ⟨hs.1,hs.2.1⟩, fun hs => ⟨hs.1,hs.2,h.2⟩⟩
    simp only [indicator,he]
  rw [indicator_of_notMem h]
  have he (s : ℝ) : (s,t) ∉ halfSquare := fun hs => h ⟨hs.1.trans hs.2.1,hs.2.2⟩
  simp only [indicator_of_notMem (he _), integral_zero]

private theorem chart (ht : 0 < turn a b c) (f : Pt → ℝ) :
    (∫ x in {x | OpenTri a b c x}, f x) =
      turn a b c * ∫ z in halfSquare, f (triangleMap a b c z + a) := by
  let L := (triangleMap a b c).toContinuousLinearMap
  have hd : L.det = turn a b c := triangle_det a b c
  have hi : Function.Injective (triangleMap a b c) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    have hz := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
    exact ht.ne' ((triangle_det a b c).symm.trans hz)
  have hinj : InjOn (fun z => triangleMap a b c z + a) halfSquare :=
    fun _ _ _ _ h => hi (add_right_cancel h)
  have hf : ∀ x ∈ halfSquare, HasFDerivWithinAt
      (fun z => triangleMap a b c z + a) L halfSquare x :=
    fun _ _ => (L.hasFDerivAt.add_const a).hasFDerivWithinAt
  rw [triangle_image ht,Set.image_image,
    integral_image_eq_integral_abs_det_fderiv_smul volume square_measurable
      (f' := fun _ => L) hf hinj f]
  simp only [hd,abs_of_pos ht,smul_eq_mul,integral_const_mul]

private theorem integrate_slice (hf : Test f) (a b c : Pt) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, diff (b-c) f (triangleMap a b c (s,t) + a)) =
      f (a + t • (b-a)) - f (a + t • (c-a)) := by
  let z := fun s : ℝ => a + t • (c-a) + s • (b-c)
  have he (s : ℝ) : triangleMap a b c (s,t) + a = z s := by
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    ext <;> simp [z] <;> ring
  have hd (s : ℝ) : HasDerivAt z (b-c) s := by
    simpa only [one_smul,id] using
      (((hasDerivAt_id s).smul_const (b-c)).const_add (a + t • (c-a)))
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have he' : z t = a + t • (b-a) := by ext <;> simp [z] <;> ring
  have he₀ : z 0 = a + t • (c-a) := by simp [z]
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (z s)) (f' := fun s => diff (b-c) f (z s))
      (fun s _ => (hf.differentiable (z s)).hasFDerivAt.comp_hasDerivAt s (hd s))
      (((hf.partialD _).smooth.continuous.comp hz).intervalIntegrable _ _),he',he₀]

/-- FTC on each parallel slice of the open triangle. -/
private theorem integrate_direction (ht : 0 < turn a b c) (hf : Test f) :
    (∫ x in {x | OpenTri a b c x}, diff (b-c) f x) =
      turn a b c * (edgeAvg f a b - edgeAvg f a c) := by
  have h₁ (d : Pt) : Continuous (fun t : ℝ => f (a + t • (d-a))) :=
    hf.smooth.continuous.comp (by fun_prop : Continuous (fun t : ℝ => a + t • (d-a)))
  have h₂ : Continuous (fun z => diff (b-c) f (triangleMap a b c z + a)) :=
    (hf.partialD _).smooth.continuous.comp ((triangleMap a b c).continuous_of_finiteDimensional.add
      continuous_const)
  rw [chart ht,slice_integral h₂]
  congr 1
  unfold edgeAvg
  rw [← intervalIntegral.integral_sub ((h₁ b).intervalIntegrable _ _) ((h₁ c).intervalIntegrable _ _),
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  exact fun t h => integrate_slice hf _ _ _ t h.1.le

private theorem split_direction (hf : Test f) (s : Set Pt) (v : Pt) :
    (∫ x in s, diff v f x) =
      v.1 * (∫ x in s, diff e₁ f x) + v.2 * (∫ x in s, diff e₂ f x) := by
  have he (x : Pt) : diff v f x = v.1 * diff e₁ f x + v.2 * diff e₂ f x := by
    have hv : v.1 • e₁ + v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
    unfold diff
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,hv]
  simp_rw [he]
  rw [integral_add ((hf.partialD e₁).integrable.integrableOn.const_mul _)
      ((hf.partialD e₂).integrable.integrableOn.const_mul _),
    integral_const_mul,integral_const_mul]

/-- Green's formula for a counterclockwise triangle. Its proof uses only
two one-dimensional sweeps and the affine Jacobian. -/
theorem triangle (ht : 0 < turn a b c) (hf : Test f) :
    (∫ x in {x | OpenTri a b c x}, diff e₁ f x) =
      (b.2-a.2)*edgeAvg f a b + (c.2-b.2)*edgeAvg f b c + (a.2-c.2)*edgeAvg f c a ∧
    (∫ x in {x | OpenTri a b c x}, diff e₂ f x) =
      (a.1-b.1)*edgeAvg f a b + (b.1-c.1)*edgeAvg f b c + (c.1-a.1)*edgeAvg f c a := by
  have hr : turn b c a = turn a b c := by simp only [turn,cross,csub]; ring
  have he : {x | OpenTri b c a x} = {x | OpenTri a b c x} := by
    ext x; simp only [mem_setOf_eq,OpenTri]; tauto
  have h₁ := integrate_direction ht hf
  have h₂ := integrate_direction (hr.symm ▸ ht : 0 < turn b c a) hf
  rw [split_direction hf,edgeAvg_rev f c a] at h₁
  rw [he,hr,split_direction hf,edgeAvg_rev f a b] at h₂
  constructor <;> apply mul_left_cancel₀ ht.ne' <;>
    simp only [Prod.fst_sub,Prod.snd_sub,turn,cross,csub] at h₁ h₂ ⊢
  · linear_combination (c.2-a.2)*h₁ - (b.2-c.2)*h₂
  · linear_combination (b.1-c.1)*h₂ - (c.1-a.1)*h₁

end Stokes

end PlanarLJ.Cap
