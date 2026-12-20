import CapOptBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Optimum

open Smooth Knothe Body Slice Calibration
open scoped ContDiff
variable {E K : Set Pt} {τ a b s t r : ℝ} {T R L : Pt → Pt} {g w f : Pt → ℝ} {u v : Pt}

theorem Sharp.rotate (h : Sharp E K τ) (hu : unit u) :
    Sharp (rot u ⁻¹' E) (rot u ⁻¹' K) τ := by
  have ha : rot u ⁻¹' K = rot (u.1,-u.2) '' K := by
    have ht : rot (u.1,-u.2) = Rim.axes u := by
      ext x <;> simp only [rot,Rim.axes,cross,dot] <;> ring
    rw [ht]
    ext x
    constructor
    · exact fun hx => ⟨_,hx,Rim.axes_rot hu x⟩
    · rintro ⟨p,hp,rfl⟩
      simpa only [Set.mem_preimage,Rim.rot_axes hu] using hp
  have hb : volume.real (rot u ⁻¹' E) = volume.real E := by
    rw [measureReal_def,rot_preimage hu]
    rfl
  refine ⟨rot_source hu h.source,?_,h.pos,?_,?_⟩
  · rw [ha]
    exact h.target.rotated (by simpa only [unit,norm2,dot,neg_mul_neg] using hu)
  · rw [hb,← h.area,measureReal_def,rot_preimage hu]
    rfl
  intro T g hm ht hg hw
  let G := g ∘ Rim.axes u
  have hh : G ∘ rot u = g := funext fun x => congrArg g (Rim.axes_rot hu x)
  have hi := (rot_embed hu).measurableEmbedding
  have hp := rot_preserving hu
  have hi' : Integrable G := by rwa [← hp.integrable_comp_emb hi,hh]
  have hv : Calibration.Weak (turn u T) G := by
    intro w hw' hn
    simp_rw [← Knothe.work_eq]
    rw [← hp.integral_comp hi (fun x => w x * G x),← hp.integral_comp hi (Knothe.work (turn u T) w)]
    have hl := hw _ (rot_test hu hw') (fun _ => hn _)
    simp_rw [← Knothe.work_eq] at hl
    simp only [Function.comp_apply,turn_work hu hw',G,Rim.axes_rot hu]
    exact hl
  have hl := h.ceiling ((rot_continuous u).measurable.comp
    (hm.comp (axes_cont u).measurable)) (fun p => ht (Rim.axes u p)) hi' hv
  rw [← hp.setIntegral_preimage_emb hi] at hl
  rw [hb]
  simpa only [G,Function.comp_apply,Rim.axes_rot hu] using hl

end Optimum

end PlanarLJ.Cap
