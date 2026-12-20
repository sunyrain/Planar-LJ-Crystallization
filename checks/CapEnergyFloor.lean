import CapEnergyFloorBase
import CapTraceFrame
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical
open Push Trace

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}

variable {c : Pt → ℝ} {z : Pt → Pt} {D : Set Pt} {P : Measure Pt} [IsFiniteMeasure P]

/-- Freeze the exterior windows first. The complementary square test
equals one on a prescribed compact set avoided by those windows. -/
theorem energy_outside (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hc : CellLaw B Real.sqrt c) (hz : Smooth.Converges (Smooth.tags h Y) z)
    (he : Exterior c z D P) {A : Set Pt} (ha : A ⊆ D) (hk : IsCompact A)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ ψ : Cut, (∀ x ∈ A, ψ.f x = 1) ∧ ∀ᶠ j in atTop,
      P.real Set.univ + (Y j).testEnergy B (fun x => ψ.f x^2) ≤
        (Y j).ε * delta B (Y j).X + δ := by
  have h₀ := he.boundary (testable hy hb hm hz)
  obtain ⟨n,w,ho,hw,hm',hP⟩ := h₀ A ha hk (δ/2) (by positivity)
  refine ⟨outside ho,fun x hx => by simp [outside,fun i => hm' i x hx],?_⟩
  let a := δ/2 / (n+1:ℝ)
  have h₁ : 0 < a := by unfold a; positivity
  have h₂ : ∀ᶠ j in atTop, ∀ i, (w i).r*c (w i).ν - (w i).slack ≤
      (Y j).testEnergy B (w i).weight + a :=
    eventually_all.mpr fun i => window_floor hb (J.comparison hb) hc hy.mesh (hw i) h₁
  filter_upwards [h₂] with j hj
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have heq : a * (n+1:ℝ) = δ/2 := div_mul_cancel₀ _ (by positivity)
  have hs := split_windows J (Y j) ho
  unfold Layer.rest at hs
  linarith only [h₁,heq,hs,hh,hP]

/-- Domination at equality, for every cutoff supported on the compact
set at the sampled sites. No regularity of its boundary is needed. -/
theorem energy_upper (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hc : CellLaw B Real.sqrt c) (hz : Smooth.Converges (Smooth.tags h Y) z)
    (he : Exterior c z D P) (ht : e = P.real Set.univ)
    (χ : Cut) {A : Set Pt} (hk : IsCompact A)
    (ha : ∀ᶠ j in atTop, ∀ x ∈ (Y j).X, (Y j).point x ∉ A → χ.f ((Y j).point x) = 0)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ j in atTop, (Y j).testEnergy B χ.f ≤ P.real A + δ := by
  have hδ : 0 < δ/3 := by positivity
  obtain ⟨ψ,hψ,hout⟩ := energy_outside hy hb hm hc hz (off_compact he hk)
    (Set.Subset.rfl) hk _ hδ
  have hle : ∀ᶠ j in atTop, ∀ x ∈ (Y j).X, χ.f ((Y j).point x) ≤ ψ.f ((Y j).point x)^2 := by
    filter_upwards [ha] with j hj
    intro x hx
    by_cases hm' : (Y j).point x ∈ A
    · rw [hψ _ hm',one_pow]
      exact (χ.range _).2
    rw [hj x hx hm']
    exact sq_nonneg _
  filter_upwards [hout,Energy.compare hy hb hm ψ χ hle hδ,hy.energy _ hδ] with j ho hi hu
  rw [measureReal_restrict_apply_univ,measureReal_compl hk.measurableSet] at ho
  linarith only [ho,hi,hu,ht]

theorem energy_total (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hc : CellLaw B Real.sqrt c) (hz : Smooth.Converges (Smooth.tags h Y) z)
    (he : Exterior c z D P) (ht : e = P.real Set.univ) :
    Tendsto (fun j => (Y j).testEnergy B (fun _ => 1)) atTop (𝓝 (P.real Set.univ)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hδ : 0 < δ/3 := by positivity
  obtain ⟨ψ,_,hout⟩ := energy_outside hy hb hm hc hz he (Set.empty_subset _) isCompact_empty _ hδ
  filter_upwards [hout,Energy.square_floor hy hb hm ψ hδ,hy.energy _ hδ] with j ho hi hu
  rw [Real.dist_eq,Energy.one,abs_lt]
  constructor <;> linarith only [ho,hi,hu,ht,hd]

end PlanarLJ.Cap.Count
