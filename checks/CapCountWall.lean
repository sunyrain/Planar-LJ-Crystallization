import CapCountFrame
import CapCountSequence
import CapCountBalance
import CapCountPaid
import CapBoundaryFlux
import CapPolar
import CapCountRaw
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Smooth Classical
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {Λ μ : Measure Pt} {z : Pt → Pt}

open Trace Push.Chain
variable {G : Gradient μ z} {I : Interface G}

/-- The surface measure weighted by the support function in the
selected frame, without making any branch choice for the phase. -/
def wall (S : Surface ℝ) (u : Pt) (I : Interface G) :=
  weightedCost I.perimeter (fun x => supportValue S.c (Rim.axes u (I.normal x)))

def TwoSided (S : Surface ℝ) (u : Pt) (I : Interface G) (Λ : Measure Pt) :=
  ∀ A : Set Pt, 50/51 * I.perimeter.real A ≤ Λ.real A ∧
    Λ.real A ≤ 325.460939167296 * (wall S u I).real A

theorem flux_eventually (hy : Confined B h Y e) : ∀ᶠ j in atTop, Flux (Y j) := by
  obtain ⟨R,hr⟩ := hy.family
  filter_upwards [hr.well,hr.pointed,hy.control] with j hj hp hc
  exact polar hj hp hc.2.1

variable [IsFiniteMeasure μ]

theorem wall_eq (hb : B.correct) (hi : InteriorBound S.c) (hs : S.correct B Real.sqrt)
    (hu : unit u) (ht : z =ᵐ[volume] target B S u) (I : Interface G) :
    wall S u I = cost S I := by
  have hp : ∀ᵐ x, z x = origin ∨ z x = phase u := by
    filter_upwards [ht] with x hx
    rw [hx,target]
    split <;> simp
  apply withDensity_congr_ae
  filter_upwards [Calibration.phase_on_wall I (phase_unit hu) hp] with x hx
  dsimp only [price]
  rw [hx,frame_price hb hs hi hu]

theorem wall_total (hb : B.correct) (hi : InteriorBound S.c) (hs : S.correct B Real.sqrt)
    (hu : unit u) (ht : z =ᵐ[volume] target B S u) (hf : Continuum.Field B I) :
    IsFiniteMeasure (wall S u I) ∧ (wall S u I).real Set.univ = outsideCost S.c I := by
  haveI := hf.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have hv := price_integrable (I := I) hb hs.1 hi
  have hn : ∀ᵐ x ∂I.perimeter, 0 ≤ price S.c I x := I.jump.mono fun _ h => (price_pos hi h).le
  rw [wall_eq hb hi hs hu ht,cost]
  exact ⟨cost_finite hv hn,(cost_set hv hn MeasurableSet.univ).trans setIntegral_univ⟩

theorem Limit.two_sided [IsFiniteMeasure Λ] (hl : Limit Y Λ) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hs : S.correct B Real.sqrt) (hu : unit u)
    (ht : z =ᵐ[volume] target B S u) (hf : Continuum.Field B I) (hc : Converges (tags h Y) z)
    (he : e = outsideCost S.c I) :
    TwoSided S u I Λ := by
  intro A
  constructor
  · linarith only [hl.perimeter hy hf hc (flux_eventually hy) A]
  have hu' := hl.upper hy hb hm (paid hy hb hm) hs hf hc he A
  rw [wall_eq hb (interior_direct hb (J.comparison hb) hs.1) hs hu ht]
  unfold LocalEnergy.gamma at hu'
  linarith only [hu']

theorem RawLimit.subseq (hl : RawLimit X h p Λ) {v : ℕ → ℕ} (hv : StrictMono v) :
    RawLimit X (h ∘ v) (p ∘ v) Λ := fun f hf hk => (hl f hf hk).comp hv.tendsto_atTop

end Count

end PlanarLJ.Cap
