import CapKnot
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

/-- Evaluating the differential on the field keeps changes of coordinates
and multiplication by one-sided test functions independent of any
regularity of the field itself. -/
def work (T : Pt → Pt) (w : Pt → ℝ) (p : Pt) := diff (T p) w p

theorem work_eq (T : Pt → Pt) (w : Pt → ℝ) (p : Pt) :
    work T w p = diff e₁ w p * (T p).1 + diff e₂ w p * (T p).2 := by
  have he : T p = (T p).1 • e₁ + (T p).2 • e₂ := by ext <;> simp [e₁,e₂]
  unfold work diff
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,mul_comm]

structure Drives (E : Set Pt) (τ : ℝ) (T : Pt → Pt) : Prop where
  measurable : Measurable T
  bounded : ∃ C, ∀ p, ‖T p‖ ≤ C
  law : ∀ {w : Pt → ℝ}, Test w → (∀ p, 0 ≤ w p) →
    2*τ * (∫ p in E, w p) ≤ -∫ p, work T w p

theorem Drives.lower (h : Drives E τ T) (hw : Test w) (hn : ∀ p, 0 ≤ w p) :
    2*τ * (∫ p in E, w p) ≤
      -(∫ p, diff e₁ w p * (T p).1 + diff e₂ w p * (T p).2) := by
  simp_rw [← work_eq]
  exact h.law hw hn

theorem Goal.drives (hg : Goal K g l a b) (hf : Source E)
    (ht : 0 < τ) (he : (∫ y, g y) = τ^2 * volume.real E) :
    Drives E τ (transport E g l a b) := by
  refine ⟨hg.measurable hf,hg.bound hf,?_⟩
  intro w hw hn
  simp_rw [work_eq]
  apply le_trans _ (hg.divergence hf ht he hw hn)
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    ((hg.gap_nonneg hf he ht).mono fun p hp => mul_nonneg (hn p) hp))

theorem Drives.integrable (h : Drives E τ T) (hw : Test w) :
    Integrable (work T w) := by
  obtain ⟨C,hC⟩ := h.bounded
  have ha := (hw.partialD e₁).integrable.bdd_mul h.measurable.fst.aestronglyMeasurable
    ⟨C,fun p => (norm_fst_le _).trans (hC p)⟩
  have hb := (hw.partialD e₂).integrable.bdd_mul h.measurable.snd.aestronglyMeasurable
    ⟨C,fun p => (norm_snd_le _).trans (hC p)⟩
  convert ha.add hb using 1
  ext p
  simp only [work_eq,Pi.add_apply,mul_comm]

theorem along_line (hw : Test w) (p v : Pt) :
    HasDerivAt (fun s : ℝ => w (p + s • v)) (diff v w p) 0 := by
  have hd : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hh := (hw.differentiable _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  simpa only [Function.comp_def,zero_smul,add_zero,diff] using hh

theorem axes_cont (u : Pt) : Continuous (Rim.axes u) := by
  unfold Rim.axes dot cross
  fun_prop

theorem rot_embed (hu : unit u) : IsClosedEmbedding (rot u) :=
  Function.LeftInverse.isClosedEmbedding (show Function.LeftInverse (Rim.axes u) (rot u)
    from Rim.axes_rot hu) (axes_cont u) (rot_continuous u)

theorem rot_source (hu : unit u) (h : Source E) : Source (rot u ⁻¹' E) := by
  have hh : rot u ⁻¹' E ⊆ Rim.axes u '' closure E := by
    intro x hx
    exact ⟨_,subset_closure (show rot u x ∈ E from hx),Rim.axes_rot hu x⟩
  refine ⟨(rot_continuous u).measurable h.meas,
    (h.bounded.isCompact_closure.image (axes_cont u)).isBounded.subset hh,?_⟩
  rw [measureReal_def,rot_preimage hu]
  exact h.pos


theorem rot_test (hu : unit u) (hw : Test w) : Test (w ∘ rot u) := by
  refine ⟨hw.smooth.comp ?_,hw.cpt.comp_isClosedEmbedding (rot_embed hu)⟩
  unfold rot
  fun_prop

def turn (u : Pt) (T : Pt → Pt) (p : Pt) := rot u (T (Rim.axes u p))

theorem turn_work (hu : unit u) (hw : Test w) (T : Pt → Pt) (p : Pt) :
    work (turn u T) w (rot u p) = work T (w ∘ rot u) p := by
  unfold work turn
  rw [Rim.axes_rot hu]
  have hh (s : ℝ) : rot u (p+s • T p) = rot u p+s • rot u (T p) := by
    simp only [← rotation_apply,map_add,map_smul]
  have hd := along_line (rot_test hu hw) p (T p)
  simp only [Function.comp_apply,hh] at hd
  exact (along_line hw _ _).unique hd

theorem Drives.turn (hu : unit u) (h : Drives (rot u ⁻¹' E) τ T) :
    Drives E τ (Knothe.turn u T) := by
  refine ⟨(rot_continuous u).measurable.comp (h.measurable.comp (axes_cont u).measurable),?_,?_⟩
  · obtain ⟨C,hC⟩ := h.bounded
    obtain ⟨D,hD⟩ :=
      ((isCompact_closedBall (0:Pt) C).image (rot_continuous u)).isBounded.exists_norm_le
    exact ⟨D,fun p => hD _ ⟨T (Rim.axes u p),by simpa [Metric.mem_closedBall] using hC (Rim.axes u p),rfl⟩⟩
  intro w hw hn
  have hi := (rot_embed hu).measurableEmbedding
  rw [← (rot_preserving hu).setIntegral_preimage_emb hi,
    ← (rot_preserving hu).integral_comp hi (work (Knothe.turn u T) w)]
  simp_rw [turn_work hu hw]
  exact h.law (rot_test hu hw) (fun _ => hn _)

end PlanarLJ.Cap.Knothe
