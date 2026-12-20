import CapCountFloor
import CapContinuum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

open PlanarLJ.LocalEnergy Trace Push.Chain
variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {μ Λ : Measure Pt} {A : Set Pt}

variable [IsFiniteMeasure μ] [IsFiniteMeasure Λ] {z : Pt → Pt} {G : Gradient μ z}
  {I : Interface G} {S : Surface ℝ} {P : Measure Pt} [IsFiniteMeasure P] {c : Pt → ℝ}

/-- The unused energy bounds the excess of the defect bill over the
exterior measure simultaneously on all sets. -/
theorem Limit.residual (hl : Limit Y Λ) (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hp : Paid J Y) (hc : CellLaw B Real.sqrt c)
    (hz : Smooth.Converges (Smooth.tags h Y) z) {D : Set Pt} (he : Exterior c z D P)
    (A : Set Pt) : gamma * Λ.real A ≤ P.real A + (e - P.real Set.univ) := by
  have budget (K : Set Pt) (hk : IsCompact K) :
      gamma * Λ.real K ≤ P.real K + (e-P.real Set.univ) := by
    have ht := (off_compact he hk).boundary (testable hy hb hm hz)
    have hh := ht.balance hb hc hy.mesh (cubic_vanish hy) hy.energy
      (Set.Subset.rfl) hk (hl.floor hp hk)
    rw [measureReal_restrict_apply_univ,measureReal_compl hk.measurableSet] at hh
    linarith only [hh]
  by_contra! hn
  let δ := (gamma * Λ.real A - (P.real A + (e-P.real Set.univ)))/(2*gamma)
  have hd : 0 < δ := div_pos (sub_pos.mpr hn) (mul_pos (by norm_num) gamma_pos)
  obtain ⟨K,ha,hk,hu⟩ := compact_part Λ (measurableSet_toMeasurable P A) hd
  have hf := (measureReal_mono (μ := Λ) (subset_toMeasurable P A)).trans hu
  have ht := measureReal_mono (μ := P) ha
  rw [measureReal_def,measureReal_def,measure_toMeasurable] at ht
  have hr : δ*(2*gamma) = _ := div_mul_cancel₀ _ (mul_pos (by norm_num) gamma_pos).ne'
  linarith only [hn,hr,budget K hk,show P.real K ≤ P.real A from ht,
    mul_le_mul_of_nonneg_left hf gamma_pos.le]

def cost (S : Surface ℝ) (I : Interface G) :=
  weightedCost I.perimeter (price S.c I)

/-- At equality there is no residual available for incomplete stars. -/
theorem Limit.upper (hl : Limit Y Λ) (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hp : Paid J Y) (hs : S.correct B Real.sqrt)
    (hf : Continuum.Field B I) (hz : Smooth.Converges (Smooth.tags h Y) z)
    (he : e = outsideCost S.c I) (A : Set Pt) :
    gamma * Λ.real A ≤ (cost S I).real A := by
  haveI := hf.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have hi := interior_direct hb (J.comparison hb) hs.1
  have hv := price_integrable (I := I) hb hs.1 hi
  have hn : ∀ᵐ x ∂I.perimeter, 0 ≤ price S.c I x := I.jump.mono fun _ h => (price_pos hi h).le
  haveI := cost_finite hv hn
  have ht := hl.residual hy hb hm hp hs.1 hz (hf.regular.exterior hb hs.1 hi) A
  rw [cost_set hv hn MeasurableSet.univ,setIntegral_univ,he,outsideCost,sub_self,add_zero] at ht
  exact ht

end Count

end PlanarLJ.Cap
