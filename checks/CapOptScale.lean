import CapOptBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

open Push.Chain Classical
variable {B : Bulk ℝ} {S : Surface ℝ} {q p : Pt} {z : Pt → Pt}

theorem Sharp.scale_eq (h : Sharp E K τ) (hb : B.correct)
    (hv : volume.real E = B.b) (ha : volume.real K = S.A) :
    √(B.b/S.A) = τ⁻¹ := by
  have ht := h.pos
  have hh := hb.1
  have he := h.area
  rw [ha,hv] at he
  rw [he,show B.b / (τ^2 * B.b) = (τ⁻¹)^2 by field_simp,Real.sqrt_sq (by positivity)]

theorem copy_set (B : Bulk ℝ) (S : Surface ℝ) (u p : Pt) :
    {x | crystal B Real.sqrt S.c S.A u (x-p)} =
      (fun w => scale (√(B.b/S.A)) (rot u w) + p) '' {w | wulff S.c w} := by
  ext x
  simp only [Set.mem_setOf_eq,crystal,Set.mem_image,sub_eq_iff_eq_add]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem covered (hb : B.correct) (hs : S.correct B Real.sqrt) (hu : unit u)
    (h : Sharp E (rot u '' {w | wulff S.c w}) τ)
    (hv : volume.real E = B.b)
    (hi : ∀ᵐ x ∂volume.restrict E, τ • (x-p) ∈ rot u '' {w | wulff S.c w}) :
    ∀ᵐ x, x ∈ E ↔ crystal B Real.sqrt S.c S.A u (x-p) := by
  let D := {x | crystal B Real.sqrt S.c S.A u (x-p)}
  have he := h.scale_eq hb hv ((Body.rot_area hu _).trans (Body.area hs))
  have hl : E ≤ᵐ[volume] D := by
    filter_upwards [(ae_restrict_iff' h.source.meas).mp hi] with x hx hx'
    obtain ⟨w,hw,hw'⟩ := hx hx'
    change crystal B Real.sqrt S.c S.A u (x-p)
    refine ⟨w,hw,?_⟩
    rw [he,hw']
    change x-p = τ⁻¹ • τ • (x-p)
    rw [inv_smul_smul₀ h.pos.ne']
  have hd : IsCompact D := by
    unfold D
    rw [copy_set]
    apply (compact_wulff S.c).image
    unfold scale rot
    fun_prop
  have ht : volume.real D = volume.real E := by
    unfold D
    have ha := hs.2.1
    have hb' := hb.1
    rw [copy_set,move_wulff hs hu,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ ha.ne',hv]
  have hle := (ENNReal.toReal_le_toReal hd.measure_lt_top.ne
    h.source.bounded.measure_lt_top.ne).mp ht.le
  have hz := ae_eq_of_ae_subset_of_measure_ge hl hle
    h.source.meas.nullMeasurableSet hd.measure_lt_top.ne
  exact hz.mono fun _ h₀ => iff_of_eq h₀

/-- The null-set conventions of the scalar and complex statements
are the same. The phase is the sixth power of the crystal frame. -/
theorem phase_copy (hq : unit q)
    (he : ∀ᵐ x, solid z x = E.indicator (fun _ => (1:ℝ)) x)
    (hp : ∀ᵐ x, z x = origin ∨ z x = q)
    (hc : ∀ᵐ x, x ∈ E ↔ crystal B Real.sqrt S.c S.A (Trace.root q) (x-p)) :
    Single B S z p (Trace.root q) := by
  have hw := Window.unit_sixth (Trace.root_unit q)
  rw [Trace.sixth_root hq] at hw
  filter_upwards [he,hp,hc] with x hx hz ht
  by_cases ha : x ∈ E
  · rw [Set.indicator_of_mem ha] at hx
    have hq' := hz.resolve_left (fun h₀ => by simp [solid,h₀,norm2,dot,origin] at hx)
    rw [if_pos (ht.mp ha),hq']
    exact hw
  rw [Set.indicator_of_notMem ha] at hx
  have hz' := hz.resolve_right (fun hv => by
    rw [solid,hv,show norm2 q = 1 from hq] at hx
    exact one_ne_zero hx)
  rw [if_neg (mt ht.mpr ha),hz']
  rfl

end Optimum

end PlanarLJ.Cap
