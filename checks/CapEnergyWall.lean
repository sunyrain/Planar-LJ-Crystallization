import CapEnergyEdit
import CapEnergyFloor
import CapEnergyRamp
import CapCountWall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical


open Smooth Trace Chain
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {P μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}

/-- The signed site excesses converge on each fixed Lipschitz test.
The test need not be bounded, and the sites and scale are the original
ones. This is not a bound on the variation of the signed measures. -/
def EnergyLaw (B : Bulk ℝ) (X : ℕ → Config ℝ) (h : ℕ → ℕ)
    (p : ℕ → Pt) (P : Measure Pt) : Prop :=
  ∀ (f : Pt → ℝ) ⦃L : NNReal⦄, LipschitzWith L f → Integrable f P ∧
    Tendsto (fun j => rawEnergy B (h j) (p j) (X (h j)) f) atTop (𝓝 (∫ x, f x ∂P))

theorem energy_wall [IsFiniteMeasure μ] (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hs : S.correct B Real.sqrt)
    (hf : ∀ n, minimum B n (F n)) (hx : GroundSequence B F X) (hp : Prepared B X h Y)
    (hu : unit u) (ht : z =ᵐ[volume] target B S u) (hd : Continuum.Field B I)
    (hc : Converges (tags h Y) z) (he : e = outsideCost S.c I) :
    EnergyLaw B X h (fun j => (Y j).p) (wall S u I) := by
  have hi := interior_direct hb (J.comparison hb) hs.1
  haveI := hd.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have hw := wall_total hb hi hs hu ht hd
  haveI := hw.1
  have ha : Exterior S.c z I.rimᶜ (wall S u I) := by
    rw [wall_eq hb hi hs hu ht]
    exact hd.regular.exterior hb hs.1 hi
  have hup := energy_upper hy hb hm hs.1 hc ha (he.trans hw.2.symm)
  have htot := energy_total hy hb hm hs.1 hc ha (he.trans hw.2.symm)
  intro f L hl
  constructor
  · obtain ⟨C,hC⟩ := (Ramp.compact_domain B).exists_bound_of_continuousOn hl.continuous.continuousOn
    exact (integrable_const C).mono' hl.continuous.aestronglyMeasurable
      ((wall_domain hy hup htot).mono hC)
  have hh := (raw_sub_energy_continuous hb (J.comparison hb) hf hx hy hp hl.continuous).add
    (energy_limit hy hup htot hl)
  simpa only [sub_add_cancel,zero_add] using hh

end Count

end PlanarLJ.Cap
