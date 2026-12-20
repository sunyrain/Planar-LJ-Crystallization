import CapActualFaces
import CapEdit
import FrontExact
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ}
  {h : ℕ → ℕ} {p : ℕ → Pt} {S : Surface ℝ} {u : Pt} {Y : ℕ → Layer}

/-- The translation aligning the crystal need not be the one chosen
in advance to confine the layers to a common ball. -/
theorem joint_of_edits (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ k, minimum B k (F k)) (hs : S.correct B Real.sqrt)
    (hx : GroundSequence B F X) (hi : Increasing h) (hp : Prepared B X h Y)
    (hu : unit u) (ha : Tendsto (fun j =>
      L1Error (h j) (p j) (Y j).X (crystal B Real.sqrt S.c S.A u) u) atTop (𝓝 0)) :
    jointAlong B Real.sqrt S X h p u :=
  joint_of_alignment hb K hm hs hx hi hu
    (transfer_alignment (Y := fun j => {Y j with p := p j}) hb hm hx hi hp hu ha)

/-- This records the logical strength of the remaining input. The
reverse implication uses the scalar characterization of the abstract
front and is not an existence proof of actual limiting fields. -/
theorem profiles_iff_alignment (hb : B.correct) (K : Comparison B Real.sqrt)
    (hs : S.correct B Real.sqrt) (hm : ∀ n, minimum B n (F n)) :
    ProfilesAvailable B Real.sqrt S F ↔
    expansion B Real.sqrt S F ∧
      ∀ X, GroundSequence B F X → ∀ f, Increasing f →
        ∃ g p u, Increasing g ∧ unit u ∧ Aligned B S X (fun j => f (g j)) p u := by
  constructor
  · intro hp
    have hbulk := finiteSharp realField hb packing_eleven K
    have hu := underfilledFrom18 realField hb hs (PlanarLJ.Recovery.polygon_recovery hb hs)
    obtain ⟨he,hh⟩ := concludeAbstractTarget realField hb hs hm hbulk
      (interior_direct hb K hs.1) hu hp
    refine ⟨he,?_⟩
    intro X hx f hf
    obtain ⟨g,p,u,hg,hun,hj,_⟩ := (hh X hx).2 f hf
    exact ⟨g,p,u,hg,hun,((joint_iff _ _ _ _ _ _).mp hj).2⟩
  rintro ⟨hl,halign⟩ X hx f hf e he _ _
  have hz : e = leading B Real.sqrt S :=
    tendsto_nhds_unique (limit_iff.mp he) (limit_iff.mp (along hl hf))
  obtain ⟨g,p,u,hg,hu,ha⟩ := halign X hx f hf
  have hj := joint_of_alignment hb K hm hs hx (increaseComp hf hg) hu ha
  have hv := vacuum_of_occupation hb K hm hs hu hx (increaseComp hf hg)
    ((joint_iff _ _ _ _ _ _).mp hj).1
  refine ⟨g,hg,⟨leading B Real.sqrt S,0,0,le_rfl,le_rfl,by linarith only [hz],?_,?_⟩⟩
  · intro M _ _
    rw [mul_zero,zero_div,add_zero,leading]
    apply PlanarLJ.Strict.scalar_to_front hs.2.1 hb.1 (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hs.2.1.le hb.1.le)]
    linarith
  intro _ _
  refine Or.inr ⟨p,u,hu,hj,?_⟩
  intro r hr
  refine ⟨0,le_rfl,fun d hd => ?_⟩
  simpa only [zero_mul,zero_add] using hv r d hr hd

end PlanarLJ.Cap
