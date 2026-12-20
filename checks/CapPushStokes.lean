import CapPushCurl
import CapStokesForms
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ComplexConjugate ContDiff
open Smooth Classical

def faceMoment (N : ℕ) (p : Pt) (F : Pt → ℂ) (t : Triple) :=
  let L := Flux.modelForm (asComplex (sixth (csub t.2.1 t.1))) true
  (-(Stokes.moment N p (Complex.re ∘ F) t L).re - (Stokes.moment N p (Complex.im ∘ F) t L).im)

variable {X : Config ℝ} {N : ℕ} {Z : Layer} {M : Mesh} {F : Pt → ℂ}

theorem curlDual_sum (hw : Wide X) (N : ℕ) (p : Pt) (hc : ContDiff ℝ ∞ F)
    (hk : HasCompactSupport F) :
    curlDual (label Real.sqrt N p X) F = ∑ t ∈ triples X, faceMoment N p F t := by
  obtain ⟨hu,hv⟩ := components hc hk
  unfold curlDual dual
  simp only [Function.comp_apply]
  rw [Stokes.label_integral hw N p (hu.partialD e₂).integrable Prod.fst rfl,
    Stokes.label_integral hw N p (hv.partialD e₁).integrable Prod.fst rfl,
    Stokes.label_integral hw N p (hv.partialD e₂).integrable Prod.snd rfl,
    Stokes.label_integral hw N p (hu.partialD e₁).integrable Prod.snd rfl,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [faceMoment,Stokes.moment,Stokes.cell,Flux.modelForm,if_true,asComplex,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

theorem sample_weight (hz : Z.ε = Stokes.scaleN N) (hf : Continuous F) (a b : Pt) (u : ℂ) :
    Z.ε * (conj (sample Z F a b)*u).re =
      ((Stokes.weight N Z.p (Complex.re ∘ F) a b:ℂ) * u).re +
      ((Stokes.weight N Z.p (Complex.im ∘ F) a b:ℂ) * u).im := by
  have hp (x : Pt) : Z.point x = relocate Real.sqrt N Z.p x := by
    rw [Layer.point,relocate,natR_real,hz,Stokes.scaleN]
  have h₁ : (sample Z F a b).re = Stokes.edgeAvg (Complex.re ∘ F)
      (relocate Real.sqrt N Z.p a) (relocate Real.sqrt N Z.p b) := by
    rw [← hp,← hp]
    exact (Complex.reCLM.intervalIntegral_comp_comm (sample_integrable Z hf a b)).symm
  have h₂ : (sample Z F a b).im = Stokes.edgeAvg (Complex.im ∘ F)
      (relocate Real.sqrt N Z.p a) (relocate Real.sqrt N Z.p b) := by
    rw [← hp,← hp]
    exact (Complex.imCLM.intervalIntegral_comp_comm (sample_integrable Z hf a b)).symm
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,h₁,h₂,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,hz,Stokes.weight,Stokes.weight]
  ring

theorem Piece.model_edges (Z : Layer) (F : Pt → ℂ) (a b c : Pt) (α β γ : ℝ) :
    (face a b c α β γ).model Z F =
      -(conj (sample Z F a b) * refEdge (tint a b c) a b +
        conj (sample Z F b c) * refEdge (tint a b c) b c +
        conj (sample Z F c a) * refEdge (tint a b c) c a) := by
  simp only [model,shiftTerm,refEdge,vec,map_sub]
  ring

theorem Piece.model_good {g : Piece} (ho : g.OnMesh Z.X) (hz : Z.ε = Stokes.scaleN N)
    (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Z.ε * (g.model Z F).re = if g.Good then faceMoment N Z.p F g.triple else 0 := by
  cases g with
  | side | lone | hull => simp [model,Good]
  | face a b c α β γ =>
    simp only [model_edges,triple,Good]
    split
    · rename_i hg
      have ht : GoodTriple Z.X a b c := ⟨ho.first,ho.second,ho.third,ho.ccw,hg⟩
      obtain ⟨hu,hv⟩ := components hc hk
      rw [Complex.neg_re,Complex.add_re,Complex.add_re,mul_neg,mul_add,mul_add,
        sample_weight hz hc.continuous,sample_weight hz hc.continuous,
        sample_weight hz hc.continuous,faceMoment]
      rw [Stokes.form_identity ht hu,Stokes.form_identity ht hv]
      simp only [Complex.add_re,Complex.add_im,Flux.eval_model,if_true,tint,if_pos hg,refEdge]
      ring
    · rename_i hg
      simp [tint,hg,refEdge]

/-- The circulating model on the mesh gives the distributional
circulation of the original triangle labels exactly, even when
the empty-circle triangulation is nonunique. -/
theorem Mesh.Valid.stokes (H : M.Valid Z.X) (hs : Loose Z.X) (hp : M.Pointed Z.X)
    (hz : Z.ε = Stokes.scaleN N) (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    M.vectorModel Z F = curlDual (label Real.sqrt N Z.p Z.X) F := by
  have hw : Wide Z.X := fun _ hx _ hy hn => by linarith only [hs _ hx _ hy hn]
  rw [Mesh.vectorModel,Complex.re_sum,Finset.mul_sum,curlDual_sum hw N Z.p hc hk,
    ← H.good_sum Z.sep.1 hs hp,Drawing.goodSlots,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => Piece.model_good (H.shapes (M.pieces.get_mem i)).2 hz hc hk

end PlanarLJ.Cap.Push
