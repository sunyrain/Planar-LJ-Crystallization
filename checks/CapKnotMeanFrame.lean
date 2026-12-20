import CapKnotMean
import CapKnotDrive
import CapSliceHex
import CapPushDensity
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

def centroid (E : Set Pt) : Pt :=
  ((∫ p in E, p.1) / volume.real E,centerY E)

theorem Source.center_rot (hf : Source E) (hu : unit u) :
    centerY (rot u ⁻¹' E) = cross u (centroid E) := by
  have hi : IntegrableOn (fun p : Pt => p.1) E :=
    (continuous_fst.continuousOn.integrableOn_compact hf.bounded.isCompact_closure).mono_set
      subset_closure
  have hr := (rot_preserving hu).setIntegral_preimage_emb (rot_embed hu).measurableEmbedding
    (cross u) E
  have he (p : Pt) : cross u (rot u p) = p.2 := congrArg Prod.snd (Rim.axes_rot hu p)
  simp only [he] at hr
  rw [centerY,hr,show volume.real (rot u ⁻¹' E) = volume.real E by
    rw [measureReal_def,rot_preimage hu]; rfl]
  simp only [cross,centroid,centerY]
  rw [integral_sub (hf.snd_integrable.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul]
  ring

theorem linear_axis (f : Pt →L[ℝ] ℝ) :
    ∃ u : Pt, unit u ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ p : Pt, f p = c * cross u p := by
  let z : ℂ := ⟨f e₂,-f e₁⟩
  let v := Push.Riesz.direction z
  refine ⟨Push.xy v,?_,‖z‖,norm_nonneg _,?_⟩
  · rw [unit,Push.norm_xy,show ‖v‖ = 1 from Push.Riesz.direction_unit _,one_pow]
  intro p
  have he : p = p.1 • e₁ + p.2 • e₂ := by ext <;> simp [e₁,e₂]
  have h : ‖z‖ • v = z := Push.Riesz.direction_scale z
  have ht := congrArg Complex.re h
  have hs := congrArg Complex.im h
  simp only [Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at ht hs
  change ‖z‖ * v.re = f e₂ at ht
  change ‖z‖ * v.im = -f e₁ at hs
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  simp only [cross,Push.xy,smul_eq_mul]
  linear_combination p.1*hs - p.2*ht

theorem inside_projections (hk : Hex K) {x : Pt}
    (h : ∀ u, unit u → cross u x ≤ high (rot u ⁻¹' K)) : x ∈ K := by
  by_contra hx
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point hk.convex hk.compact.isClosed hx
  obtain ⟨u,hu,c,hc,he⟩ := linear_axis f
  have hp := (rot_embed hu).isCompact_preimage hk.compact
  have hn : (rot u ⁻¹' K).Nonempty := ⟨0,by simpa [rot] using hk.origin_mem⟩
  obtain ⟨p,hp',hy⟩ := (hp.image continuous_snd).sSup_mem (hn.image Prod.snd)
  have hv : high (rot u ⁻¹' K) = cross u (rot u p) :=
    hy.symm.trans (congrArg Prod.snd (Rim.axes_rot hu p)).symm
  apply ((hf (rot u p) hp').trans hr).not_ge
  rw [he,he,← hv]
  exact mul_le_mul_of_nonneg_left (h u hu) hc

theorem Source.projection (hf : Source E) (hu : unit u)
    (h : ∀ᵐ p ∂volume.restrict (rot u ⁻¹' E),
      τ*(p.2-centerY (rot u ⁻¹' E)) ≤ high (rot u ⁻¹' K)) :
    ∀ᵐ x ∂volume.restrict E, cross u (τ • (x-centroid E)) ≤ high (rot u ⁻¹' K) := by
  have hp := (rot_preserving hu).restrict_preimage hf.meas
  rw [← hp.map_eq]
  refine (ae_map_iff hp.measurable.aemeasurable
    ((isClosed_le ?_ continuous_const).measurableSet)).mpr ?_
  · unfold cross
    fun_prop
  filter_upwards [h] with p hx
  have he : cross u (rot u p) = p.2 := congrArg Prod.snd (Rim.axes_rot hu p)
  rw [hf.center_rot hu] at hx
  simp only [cross,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at hx he ⊢
  linarith only [hx,congrArg (fun s : ℝ => τ*s) he]

/-- The violating sets are open. A countable subfamily covers their
union, so the inequalities for individual axes hold simultaneously
outside one null set. -/
theorem Source.shape (hf : Source E) (hk : Hex K)
    (h : ∀ u, unit u → ∀ᵐ p ∂volume.restrict (rot u ⁻¹' E),
      τ*(p.2-centerY (rot u ⁻¹' E)) ≤ high (rot u ⁻¹' K)) :
    ∃ p : Pt, ∀ᵐ x ∂volume.restrict E, τ • (x-p) ∈ K := by
  let U := fun u => {x : Pt | high (rot u ⁻¹' K) < cross u (τ • (x-centroid E))}
  have ho (u : Pt) : IsOpen (U u) := isOpen_lt continuous_const
    (show Continuous (fun x => cross u (τ • (x-centroid E))) by unfold cross; fun_prop)
  obtain ⟨J,hJ,hc,he⟩ := TopologicalSpace.isOpen_biUnion_countable
    {u | unit u} U (fun u _ => ho u)
  have ha : ∀ᵐ x ∂volume.restrict E, ∀ u ∈ J,
      cross u (τ • (x-centroid E)) ≤ high (rot u ⁻¹' K) :=
    (ae_ball_iff hc).mpr fun u hu => hf.projection (hJ hu) (h u (hJ hu))
  refine ⟨centroid E,?_⟩
  filter_upwards [ha] with x hx
  apply inside_projections hk
  intro u hu
  by_contra! hv
  have hh : x ∈ ⋃ v ∈ J, U v := by
    rw [he]
    exact Set.mem_iUnion₂.mpr ⟨u,hu,hv⟩
  obtain ⟨v,hv',hv''⟩ := Set.mem_iUnion₂.mp hh
  exact (hx v hv').not_gt hv''

end PlanarLJ.Cap.Knothe
