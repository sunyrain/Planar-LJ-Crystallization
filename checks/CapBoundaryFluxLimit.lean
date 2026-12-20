import CapBoundaryFluxFace
import CapContinuum
import CapFaceBuild
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push Metric
open scoped ContDiff
open Classical

open Push.Chain

variable {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ} {z : Pt → Pt}
  {μ Λ : Measure Pt} {G : Gradient μ z} {I : Interface G} {v : Pt} {f : Pt → ℝ}

private def magnitude (u : Pt) := ‖RealCheck.asComplex u‖

private theorem magnitude_of_unit {u : Pt} (hu : unit u) : magnitude u = 1 := by
  have he : ‖RealCheck.asComplex u‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    exact hu
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow _).symm)

private theorem mag_int (N : ℕ) (p : Pt) (X : Config ℝ) :
    Integrable (magnitude ∘ label Real.sqrt N p X) :=
  tag_integrable _ _ _ magnitude (norm_zero (E := ℂ))
    (fun _ => (abs_of_nonneg (norm_nonneg _)).le)

private theorem mag_sum {N : ℕ} {Z : Layer} (hw : Wide Z.X)
    (hf : Test f) (v : Pt) :
    dual (magnitude ∘ label Real.sqrt N Z.p Z.X) (diff v f) =
      ∑ t ∈ triples Z.X, faceTest Z N v f t := by
  have hv (x : Pt) : diff v f x = v.1*diff e₁ f x + v.2*diff e₂ f x := by
    have he : v.1 • e₁+v.2 • e₂ = v := by ext <;> simp [e₁,e₂]
    unfold diff
    rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,he]
  unfold dual
  simp only [Function.comp_apply]
  rw [Stokes.label_integral hw N Z.p (hf.partialD v).integrable magnitude (norm_zero (E := ℂ))]
  apply Finset.sum_congr rfl
  intro t ht
  have hg := (mem_triples.mp ht).1
  rw [magnitude_of_unit (unitSixth (squarePos t.2.1 t.1 (leftNeq hg.2.2.2.1).symm)),one_mul]
  simp_rw [hv]
  rw [integral_add ((hf.partialD e₁).integrable.integrableOn.const_mul _)
    ((hf.partialD e₂).integrable.integrableOn.const_mul _),integral_const_mul,integral_const_mul]
  rfl

private theorem mag_limit (hf : Continuum.Field B I) (hc : Converges (tags h Y) z)
    (ht : Test f) :
    Tendsto (fun j => dual (magnitude ∘ tags h Y j) f) atTop (𝓝 (dual (solid z) f)) := by
  obtain ⟨_,_,_,hp⟩ := hf.bounded
  apply dual_continuous (fun _ => mag_int _ _ _) (bounded_parts hp hf.integrable).2.2.integrable _ ht
  have hu := hc.first.add hc.second
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_)
  have h₁ : Integrable (fun x => |(tags h Y j x).1 - (z x).1|) :=
    ((tag_integrable _ _ _ Prod.fst rfl (fun a => Complex.abs_re_le_norm (RealCheck.asComplex a))).sub
      hc.regular.fst).abs
  have h₂ : Integrable (fun x => |(tags h Y j x).2 - (z x).2|) :=
    ((tag_integrable _ _ _ Prod.snd rfl (fun a => Complex.abs_im_le_norm (RealCheck.asComplex a))).sub
      hc.regular.snd).abs
  simp only [separation,Function.comp_apply]
  rw [← integral_add h₁ h₂]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (h₁.add h₂)
  filter_upwards [solid_norm hp] with x hx
  rw [hx]
  exact (abs_norm_sub_norm_le _ _).trans (Smooth.components _ _)

private theorem end_limit (hy : Confined B h Y e) (hI : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (hv : unit v) (hf : Test f) :
    Tendsto (fun j => (Y j).ε * ∑ t ∈ triples (Y j).X, endFlux (Y j) (tangent v f) t)
      atTop (𝓝 (dual (solid z) (diff v f))) := by
  apply tendsto_of_tendsto_of_dist (mag_limit hI hc (hf.partialD v))
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨r,hr,ht⟩ := trapezoid hf (by positivity : 0 < δ/48)
  filter_upwards [hy.mesh.eventually_lt_const (half_pos hr),hy.control,layer_scale hy]
    with j hj h h'
  have hw : Wide (Y j).X := fun _ hx _ hy' hn => by linarith only [h.2.1 _ hx _ hy' hn]
  have hn : ((triples (Y j).X).card:ℝ) ≤ 2*((Y j).X.length:ℝ) := by
    exact_mod_cast triples_card hw
  have ha := Finset.sum_le_sum (s := triples (Y j).X) (fun _ h₀ =>
    face_bound hf h.1 hv (by positivity : 0 < δ/48) (by linarith only [hj] : 2*(Y j).ε < r) ht h₀)
  rw [Finset.sum_const,nsmul_eq_mul] at ha
  have hb := ha.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq]
  unfold tags
  rw [mag_sum hw hf,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans hb)
  linarith only [hd,mul_le_mul_of_nonneg_left h' hd.le]

/-- Each fixed outward direction is tested against the occupation.
The right-hand side only charges the incomplete vertices. -/
theorem Limit.directional (hl : Limit Y Λ) (hy : Confined B h Y e) (hI : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (hF : ∀ᶠ j in atTop, Flux (Y j))
    (hv : unit v) (hf : Test f) (hn : ∀ x, 0 ≤ f x) :
    dual (solid z) (diff v f) ≤ 1.02 * ∫ x, f x ∂Λ := by
  apply le_of_tendsto_of_tendsto (end_limit hy hI hc hv hf)
    ((hl f hf.smooth.continuous hf.cpt).const_mul (1.02:ℝ))
  filter_upwards [hF] with j hj
  simpa only [tangent_norm hv hn] using hj (tangent v f)

end PlanarLJ.Cap.Count
