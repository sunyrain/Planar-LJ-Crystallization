import CapCountAlign
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Smooth Classical
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {Λ μ : Measure Pt} {z : Pt → Pt}

private theorem same_limit {U : ℕ → Pt → Pt} {w : Pt → Pt}
    (hc : Converges U w) (he : w =ᵐ[volume] z) : Converges U z := by
  refine ⟨hc.regular.congr he,hc.first.congr fun j => ?_,hc.second.congr fun j => ?_⟩
  all_goals
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [Function.comp_apply,hx]

/-- Use the full sequence of prepared labels with the same limit.
This permits one fixed interface for all limits of the defect count. -/
theorem full_convergence (hb : B.correct) (hm : Margin J)
    (hf : ∀ n, minimum B n (F n)) (hx : GroundSequence B F X)
    (hy : Confined B h Y e) (hp : Prepared B X h Y)
    (ha : Aligned B S X h (fun j => (Y j).p) u)
    (ht : z =ᵐ[volume] target B S u) :
    Converges (tags h Y) z := by
  have all (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
      ∃ v : ℕ → ℕ, Converges (tags h Y ∘ n ∘ v) z := by
    obtain ⟨k,_,hk⟩ := strictMono_subseq_of_tendsto_atTop hn
    obtain ⟨v,w,μ,G,I,_,hv,hc,_⟩ := Continuum.extract (hy.subseq hk) hb hm
    have hs := hk.comp hv
    have hp' : Prepared B X (h ∘ ((n ∘ k) ∘ v)) (Y ∘ ((n ∘ k) ∘ v)) :=
      hs.tendsto_atTop.eventually hp
    have hr := raw_convergence hb hf hx (hy.subseq hs).grows hp' hc
    have ha' : Aligned B S X (h ∘ ((n ∘ k) ∘ v))
        (fun j => (Y (n (k (v j)))).p) u := ha.comp hs.tendsto_atTop
    exact ⟨k ∘ v,same_limit hc ((identifies ha' hr).trans ht.symm)⟩
  refine ⟨(target_integrable B S u).congr ht.symm,tendsto_of_subseq_tendsto ?_,
    tendsto_of_subseq_tendsto ?_⟩
  · intro n hn
    obtain ⟨v,hv⟩ := all n hn
    exact ⟨v,hv.first⟩
  intro n hn
  obtain ⟨v,hv⟩ := all n hn
  exact ⟨v,hv.second⟩

end Count

end PlanarLJ.Cap
