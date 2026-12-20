import CapCountDense
import CapPushRiesz
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

open CompactlySupported RealRMK
variable {Y : ℕ → Layer} {K : Set Pt} {C : ℝ}

theorem compact (hk : IsCompact K) (hc : 0 < C)
    (h : ∀ᶠ j in atTop, count (Y j) (fun _ => 1) ≤ C ∧ ∀ x ∈ (Y j).X, (Y j).point x ∈ K) :
    ∃ (u : ℕ → ℕ) (Λ : Measure Pt), StrictMono u ∧ IsFiniteMeasure Λ ∧ Limit (Y ∘ u) Λ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨v,hv,hs⟩ := dense_limit (Y := fun j => Y (N+j)) hk hc fun j => hN _ (Nat.le_add_right N j)
  let u (j : ℕ) := N+v j
  have hu : StrictMono u := fun _ _ h' => Nat.add_lt_add_left (hv h') N
  choose L hL using fun f : C_c(Pt,ℝ) =>
    cauchySeq_tendsto_of_complete (hs f (map_continuous f))
  have ht (f : C_c(Pt,ℝ)) : Tendsto (fun j => count (Y (u j)) f) atTop (𝓝 (L f)) := hL f
  let m : C_c(Pt,ℝ) →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun f g => by
      apply tendsto_nhds_unique (ht (f+g))
      exact ((ht f).add (ht g)).congr fun j => by simp [count,Finset.sum_add_distrib,mul_add]
    map_smul' := fun r f => by
      change L (r • f) = r*L f
      apply tendsto_nhds_unique (ht _)
      exact ((ht f).const_mul r).congr fun j => by
        simp only [count,CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,← Finset.mul_sum]
        ring }
  have hp (f : C_c(Pt,ℝ)) (hf : 0 ≤ f) : 0 ≤ m f := by
    apply ge_of_tendsto' (ht f)
    exact fun j => mul_nonneg (Y (u j)).pos.le (Finset.sum_nonneg fun x _ => hf _)
  let P := PositiveLinearMap.mk₀ m hp
  refine ⟨u,rieszMeasure P,hu,Riesz.finite_riesz P (K := C) ?_,?_⟩
  · intro f hf
    apply le_of_tendsto' (ht f)
    intro j
    exact (mono _ (g := fun _ => 1) fun _ _ => (le_abs_self _).trans (hf _)).trans
      (hN (u j) (Nat.le_add_right _ _)).1
  intro f hf hg
  let F : C_c(Pt,ℝ) := ⟨⟨f,hf⟩,hg⟩
  change Tendsto _ _ (𝓝 (∫ p, F p ∂rieszMeasure P))
  rw [integral_rieszMeasure]
  exact ht F

theorem Limit.subseq {Λ : Measure Pt} (hl : Limit Y Λ) {u : ℕ → ℕ} (hu : StrictMono u) :
    Limit (Y ∘ u) Λ := fun f hf hk => (hl f hf hk).comp hu.tendsto_atTop

end Count

end PlanarLJ.Cap
