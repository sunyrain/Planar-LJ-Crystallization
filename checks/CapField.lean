import CapContinuum
import CapRaw
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Continuum

open Push.Chain Smooth Trace

variable {B : Bulk ℝ} {S : Surface ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer}
  {e : ℝ} {z : Pt → Pt} {μ : Measure Pt} {G : Gradient μ z} {I : Interface G} {K : Set Pt} {C : ℝ}

/-- The extraction and the continuum interface are independent of the
cell cost. All admissible surface laws can be tested on the same field. -/
theorem extract (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) :
    ∃ (u : ℕ → ℕ) (z : Pt → Pt) (μ : Measure Pt) (G : Gradient μ z) (I : Interface G),
      IsFiniteMeasure μ ∧ StrictMono u ∧ Converges (tags (h ∘ u) (Y ∘ u)) z ∧ Field B I ∧
      Nonempty (Circulation J (Y ∘ u) G.variation) ∧
      9/52 * G.variation.real Set.univ ≤ e ∧
      ∀ S : Surface ℝ, S.correct B Real.sqrt →
        outsideCost S.c I + 9/52 * insideCost I ≤ e := by
  obtain ⟨u,z,V,p,hu,hc,hs,ha,hV,hp,hv,h₀,hj⟩ := hy.field_limit hb hm
  obtain ⟨μ,hμ,G,rfl⟩ := hv.variation hp hs hc.regular
  obtain ⟨I⟩ := G.interface hs hc.regular
  have hf : Field B I := ⟨hc.regular,⟨_,_,isCompact_closedBall _ _,hs⟩,ha⟩
  exact ⟨u,z,μ,G,I,hμ,hu,hc,hf,hj,h₀,fun _ ht =>
    hf.lower (hy.subseq hu) hb hm ht hc hp hv⟩

/-- Actual ground states before any edits, with both lower bounds.
Only convergence of the selected excesses is assumed. -/
theorem original {F : ℕ → ℝ} {X : ℕ → Config ℝ}
    (hb : B.correct) (hm : Margin J) (hf : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hi : Increasing h)
    (he : limit (fun j => excess B Real.sqrt F (h j)) e) :
    ∃ (u : ℕ → ℕ) (p : ℕ → Pt) (z : Pt → Pt) (μ : Measure Pt) (G : Gradient μ z) (I : Interface G),
      IsFiniteMeasure μ ∧ StrictMono u ∧
      Converges (fun j => label Real.sqrt (h (u j)) (p j) (X (h (u j)))) z ∧ Field B I ∧
      9/52 * G.variation.real Set.univ ≤ e ∧
      ∀ S : Surface ℝ, S.correct B Real.sqrt →
        outsideCost S.c I + 9/52 * insideCost I ≤ e := by
  obtain ⟨Y,hp,hy⟩ := confined_exists hb (J.comparison hb) hf hx hi he
  obtain ⟨u,z,μ,G,I,hμ,hu,hc,hl,_,h₀,hv⟩ := extract hy hb hm
  have ht : Prepared B X (h ∘ u) (Y ∘ u) := hu.tendsto_atTop.eventually hp
  exact ⟨u,fun j => (Y (u j)).p,z,μ,G,I,hμ,hu,
    raw_convergence hb hf hx (hy.subseq hu).grows ht hc,hl,h₀,hv⟩

/-- The remaining hypotheses are inequalities about a single compactly
supported continuum field. They involve no sequences or discrete data. -/
theorem layers (hb : B.correct) (hs : S.correct B Real.sqrt) (hm : Margin J)
    (hc : ComparisonLaw B S) (hr : EqualityLaw B S) : LayerEstimate J S := by
  intro h Y e hy _ hu
  obtain ⟨u,z,μ,G,I,hμ,hg,ht,hf,⟨hj⟩,_,hl⟩ := extract hy hb hm
  obtain ⟨h₀,he,_⟩ := hc.exact hf (hl S hs) hu
  let W : LocalData J S.c (outsideCost S.c I) (insideCost I) :=
    ⟨Y ∘ u,I.rimᶜ,I.rim_meas.compl,G.variation,hf.finite,rfl,
      hf.boundary (hy.subseq hg) hb hm hs ht,hj⟩
  refine ⟨u,_,_,fun _ => hg (Nat.lt_succ_self _),W,rfl,by simp [h₀,he],?_⟩
  intro _ _
  obtain ⟨p,v,hv,ha⟩ := hr hf h₀ he
  exact ⟨fun j => (Y (u j)).p+p,v,hv,alignment ht ha⟩

end Continuum

end PlanarLJ.Cap
