import CapBoundaryFluxLimit
import CapBoundaryFluxMeasure
import CapCalMin
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push Metric
open scoped ContDiff
open Classical

open Push.Chain Calibration

variable {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ} {z : Pt → Pt}
  {μ Λ : Measure Pt} {G : Gradient μ z} {I : Interface G} {f : Pt → ℝ}

private abbrev Normals := ↥{v : Pt | unit v}

private def gap (I : Interface G) (v : Normals) (x : Pt) :=
  Square.weight I x - Calibration.along v.val I.x.d I.y.d x

private def excess (I : Interface G) (Λ : Measure Pt) (f : Pt → ℝ) :=
  (∫ x, f x * Square.weight I x ∂μ) - 1.02 * ∫ x, f x ∂Λ

private theorem gap_zero (I : Interface G) (x : Pt) : ∃ v : Normals, gap I v x ≤ 0 := by
  let w := Push.asComplex (I.x.d x,I.y.d x)
  let a := Push.xy (Push.Riesz.direction w)
  have hu : unit a := by
    unfold unit a
    rw [Push.norm_xy,Push.Riesz.direction_unit,one_pow]
  have he : (I.x.d x,I.y.d x) = Square.weight I x • a := by
    have hz : Push.xy (‖w‖ • Push.Riesz.direction w) = ‖w‖ • a := by
      ext <;> simp [Push.xy,a,Complex.real_smul]
    rw [Push.Riesz.direction_scale] at hz
    rw [Square.weight_norm]
    exact hz
  refine ⟨⟨a,hu⟩,sub_nonpos.mpr ?_⟩
  change Square.weight I x ≤ dot a (I.x.d x,I.y.d x)
  rw [he]
  simp only [unit,norm2,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hu ⊢
  exact le_of_eq (by linear_combination -Square.weight I x * hu)

variable [IsFiniteMeasure μ] [IsFiniteMeasure Λ]

private theorem compact_int (hf : Test f) : Integrable f Λ :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.cpt

private theorem additive (I : Interface G) (Λ : Measure Pt) [IsFiniteMeasure Λ] :
    AddTests (excess I Λ) := by
  intro f g hf hg
  unfold excess
  simp only [add_mul]
  rw [integral_add (weighted_int (Square.weight_integrable I) hf)
    (weighted_int (Square.weight_integrable I) hg),integral_add (compact_int hf) (compact_int hg)]
  ring

omit [IsFiniteMeasure Λ] in
private theorem majorant (hl : Limit Y Λ) (hy : Confined B h Y e) (hf : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (hF : ∀ᶠ j in atTop, Flux (Y j))
    (v : Normals) : Dominates μ (excess I Λ) (gap I v) := by
  have hx := I.x.measurable
  have hy' := I.y.measurable
  have hu := Square.weight_measurable I
  have hw := Square.weight_integrable I
  have hd := along_integrable (solid_slope hf) v.val
  refine ⟨hu.sub (by unfold Calibration.along; fun_prop),hw.sub hd,?_,?_⟩
  · intro x
    have h := Trace.dot_le v.val (I.x.d x,I.y.d x)
    rw [show norm2 v.val = 1 from v.property,Real.sqrt_one,one_mul] at h
    apply sub_nonneg.mpr
    convert (le_abs_self _).trans h using 1
    simp only [Square.weight,norm2,dot,sq]
  intro φ hφ hn
  have he := hl.directional hy hf hc hF v.property hφ hn
  rw [dual,(solid_slope hf).direction v.val _ hφ] at he
  simp only [excess,gap,mul_sub]
  rw [integral_sub (weighted_int hw hφ) (weighted_int hd hφ)]
  exact sub_le_sub_left he _

/-- The outward test direction can vary pointwise. This uses scalar
smooth masks, so no continuity of the normal is required. -/
theorem Limit.test_perimeter (hl : Limit Y Λ) (hy : Confined B h Y e)
    (hf : Continuum.Field B I) (hc : Converges (tags h Y) z)
    (hF : ∀ᶠ j in atTop, Flux (Y j)) (ht : Test f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂I.perimeter) ≤ 1.02 * ∫ x, f x ∂Λ := by
  haveI : Nonempty Normals := ⟨⟨e₁,first_unit⟩⟩
  have he := Dominates.optimize (V := gap I) (additive I Λ) (majorant hl hy hf hc hF)
    (fun _ => by unfold gap Calibration.along; fun_prop)
    (integrable_zero Pt ℝ μ) (Eventually.of_forall (gap_zero I)) ht hn
  simp only [mul_zero,integral_zero,excess,sub_nonpos] at he
  rw [I.perimeter_eq]
  change (∫ x, f x ∂(μ.withDensity (fun x => ENNReal.ofReal (Square.weight I x)))) ≤ _
  rw [integral_withDensity_eq_integral_toReal_smul (Square.weight_measurable I).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Square.weight_nonneg I _),smul_eq_mul,
    mul_comm (Square.weight I _)] using he

theorem Limit.perimeter_le (hl : Limit Y Λ) (hy : Confined B h Y e) (hf : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (hF : ∀ᶠ j in atTop, Flux (Y j)) :
    I.perimeter ≤ ENNReal.ofReal 1.02 • Λ := by
  haveI := hf.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  exact measure_le_of_tests (by norm_num) fun _ ht hn => hl.test_perimeter hy hf hc hF ht hn

/-- The lower defect density bound holds on every set. -/
theorem Limit.perimeter (hl : Limit Y Λ) (hy : Confined B h Y e) (hf : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (hF : ∀ᶠ j in atTop, Flux (Y j)) (A : Set Pt) :
    I.perimeter.real A ≤ 1.02 * Λ.real A :=
  real_le_of_measure (by norm_num) (hl.perimeter_le hy hf hc hF) A

end PlanarLJ.Cap.Count
