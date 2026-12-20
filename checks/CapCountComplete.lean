import CapTravel
import CapEnergyWall
import CapBoundarySupport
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

/-- One perimeter and outward normal for all subsequential limits of
the original incomplete-site count in the prescribed coordinates.
The local energy of that entire aligned sequence converges to its boundary cost. -/
def DensityLaw (B : Bulk ℝ) (S : Surface ℝ) (X : ℕ → Config ℝ)
    (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt) : Prop :=
  ∃ (z : Pt → Pt) (μ : Measure Pt) (G : Gradient μ z) (I : Interface G),
    IsFiniteMeasure μ ∧ Continuum.Field B I ∧ z =ᵐ[volume] target B S u ∧
    IsFiniteMeasure I.perimeter ∧
    IsFiniteMeasure (wall S u I) ∧ (wall S u I).real Set.univ = leading B Real.sqrt S ∧
    EnergyLaw B X h p (wall S u I) ∧
    ∀ v : ℕ → ℕ, StrictMono v →
      (∃ (w : ℕ → ℕ) (Λ : Measure Pt), StrictMono w ∧ IsFiniteMeasure Λ ∧
        RawLimit X (h ∘ v ∘ w) (p ∘ v ∘ w) Λ) ∧
      ∀ Λ : Measure Pt, IsFiniteMeasure Λ → RawLimit X (h ∘ v) (p ∘ v) Λ →
        TwoSided S u I Λ ∧ NoAtoms Λ ∧ Λ (frontier {x | crystal B Real.sqrt S.c S.A u x})ᶜ = 0

theorem TwoSided.ac [IsFiniteMeasure Λ] (ht : TwoSided S u I Λ) :
    Λ ≪ I.perimeter := by
  intro A ha
  have hz : wall S u I A = 0 := cost_ac _ _ ha
  have hu := (ht A).2
  rw [measureReal_def,measureReal_def,hz,ENNReal.toReal_zero,mul_zero] at hu
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hu ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

theorem density (hb : B.correct) (hm : Margin J) (hs : S.correct B Real.sqrt)
    (hf : ∀ n, minimum B n (F n)) (he : expansion B Real.sqrt S F)
    (hx : GroundSequence B F X) (hi : StrictMono h) (hu : unit u)
    (ha : JointLebesgue B S X h p u) : DensityLaw B S X h p u := by
  have hi' : Increasing h := fun _ => hi (Nat.lt_succ_self _)
  have he' : limit (fun j => excess B Real.sqrt F (h j)) (leading B Real.sqrt S) :=
    limit_iff.mpr ((limit_iff.mp he).comp hi.tendsto_atTop)
  obtain ⟨Z,hq,hz⟩ := confined_exists hb (J.comparison hb) hf hx hi' he'
  let R := centered Z p
  have hr : Prepared B X h R := hq
  have hy := recenter hb (J.comparison hb) hf hs hu hx hi' ha.1 hq hz
  obtain ⟨g,z,μ,G,I,hμ,hg,hc,hd,_,_,hl⟩ := Continuum.extract hy hb hm
  have hy' := hy.subseq hg
  have hp' : Prepared B X (h ∘ g) (R ∘ g) := hg.tendsto_atTop.eventually hr
  have hconv := raw_convergence hb hf hx hy'.grows hp' hc
  have hg' : Aligned B S X (h ∘ g) (p ∘ g) u := ha.2.comp hg.tendsto_atTop
  have ht := identifies hg' hconv
  have hc' := full_convergence hb hm hf hx hy hr (show Aligned B S X h p u from ha.2) ht
  haveI := hd.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have hw := wall_total hb (interior_direct hb (J.comparison hb) hs.1) hs hu ht hd
  have htot := hl S hs
  have ho : outsideCost S.c I = leading B Real.sqrt S :=
    (Continuum.ComparisonLaw.exact (Travel.comparison hb hs) hd htot le_rfl).2.1
  have hE := energy_wall hy hb hm hs hf hx hr hu ht hd hc' ho.symm
  have hpos : (fun j => (R j).p) = p := rfl
  rw [hpos] at hE
  refine ⟨z,μ,G,I,hμ,hd,ht,inferInstance,hw.1,hw.2.trans ho,hE,fun v hv => ⟨?_,?_⟩⟩
  · obtain ⟨w,Λ,hw',hΛ,hc''⟩ := compact_count (hy.subseq hv) hb hm
    have hp'' : Prepared B X (h ∘ (v ∘ w)) (R ∘ (v ∘ w)) :=
      (hv.comp hw').tendsto_atTop.eventually hr
    exact ⟨w,Λ,hw',hΛ,(raw_iff hb hf hx (hy.subseq (hv.comp hw')) hp'').mpr hc''⟩
  intro Λ hΛ hlim
  have hrv : Prepared B X (h ∘ v) (R ∘ v) := hv.tendsto_atTop.eventually hr
  have ht' := (raw_iff hb hf hx (hy.subseq hv) hrv).mp hlim
  have hh := ht'.two_sided (hy.subseq hv) hb hm hs hu ht hd (hc'.subseq hv) ho.symm
  haveI := wall_diffuse hd
  exact ⟨hh,⟨fun x => hh.ac (measure_singleton x)⟩,hh.ac (wall_support hd hu ht)⟩

end Count

end PlanarLJ.Cap
