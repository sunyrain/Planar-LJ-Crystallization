import SignField
import CapOptimum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ}

/-- The layer argument obtains zero internal variation before invoking
any equality characterization. Its geometric margin is 9/52 - 25M/212. -/
theorem full_layers (hb : B.correct) (hs : S.correct B Real.sqrt) :
    LayerEstimate (comparisonKernel hb) S :=
  Continuum.layers hb hs (exact_margin hb) (Travel.comparison hb hs) (Optimum.equality hb hs)

/-- The result applies to every choice of valid data in the original
model and to every ground-state sequence for those data. -/
theorem single_crystal (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) : RealConclusions B S F :=
  PlanarLJ.Cap.conclusions hb ((comparisonKernel hb).comparison hb) hs hm (sharp_bulk hb)
    (PlanarLJ.Recovery.recovery_upper hb hs hm) ((full_layers hb hs).limits hb hs hm)

/-- The original profile interface follows as a corollary. The direct
selection proof above does not use this converse. -/
theorem profiles_available (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) : ProfilesAvailable B Real.sqrt S F := by
  have hc := single_crystal hb hs hm
  apply (remaining_iff hb hm hs).mpr
  constructor
  · unfold expansion
    apply limit_iff.mpr
    simpa only [natR_real] using hc.2.1
  intro X hx f hf
  obtain ⟨g,p,u,hg,hu,hj,_⟩ := (hc.2.2 _ hx).2 f (strictMono_nat_of_lt_succ hf)
  exact ⟨g,p,u,fun j => hg (Nat.lt_succ_self j),hu,hj.2⟩

/-- The original real-number target, without any supplied hypotheses. -/
theorem real_target : RealTarget := by
  obtain ⟨B,hb⟩ := bulkExists realField
  obtain ⟨F,hm⟩ := minimumSequence realField hb
  obtain ⟨c,hc⟩ := cellLawExists realField hb (sharp_bulk hb)
  obtain ⟨A,hs⟩ := surfaceCorrect realField hc
    (interior_direct hb ((comparisonKernel hb).comparison hb) hc)
  exact ⟨B,⟨c,A⟩,F,hb,hs,hm,single_crystal hb hs hm⟩

end Interpolation

end PlanarLJ.Spectral
