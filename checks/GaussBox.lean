import GaussSum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def site (b : ℝ) (p : Index) : Pt := latticePoint b p.1 p.2

theorem metric_eq {B : Bulk ℝ} (hb : B.correct) (p : Index) :
    norm2 (site B.b p) = form p := by
  rw [site,triMetric hb.2.1]
  unfold form
  ring

private theorem inj_site {b : ℝ} (hb : 0 < b) : Function.Injective (site b) := by
  intro p q h
  obtain ⟨h₁,h₂⟩ := latticeInj hb (show latticePoint b p.1 p.2 = latticePoint b q.1 q.2 from h)
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem vsum_eq_sum (L : List Pt) (f : Pt → ℝ) :
    vsum L f = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,← ih]; rfl

/-- Transfer an unconditional sum on coefficient pairs to the very same
ordered lattice boxes used by the original energy and origin theorems. -/
theorem lattice_limit {B : Bulk ℝ} (hb : B.correct) {f : ℝ → ℝ} {s : ℝ}
    (h : HasSum (fun p => f (form p)) s) :
    Tendsto (fun k => vsum (latticeBox B.b k) (fun p => f (norm2 p))) atTop (𝓝 s) := by
  classical
  let S := fun k => (latticeBox B.b k).toFinset
  let F := fun k => (S k).preimage (site B.b) (inj_site hb.1).injOn
  have hf : Tendsto F atTop atTop := by
    apply tendsto_atTop.mpr
    intro I
    change ∀ᶠ k in atTop, ∀ ⦃i⦄, i ∈ I → i ∈ F k
    apply (eventually_all_finset I).mpr
    intro p _
    have hl : Lattice B.b (site B.b p) := ⟨p.1,p.2,by simp [site,intR_real]⟩
    obtain ⟨j,hj⟩ := latticeToBox hl
    filter_upwards [eventually_ge_atTop j] with k hk
    exact Finset.mem_preimage.mpr (List.mem_toFinset.mpr (boxGrows _ hk hj))
  have he (k : ℕ) : (∑ i ∈ F k, f (form i)) =
      vsum (latticeBox B.b k) (fun p => f (norm2 p)) := by
    simp_rw [← metric_eq hb]
    rw [vsum_eq_sum,← List.sum_toFinset _ (latticeNodup hb.1 k)]
    refine Finset.sum_preimage _ _ _ (fun p => f (norm2 p)) ?_
    intro p hp hn
    obtain ⟨i,j,rfl⟩ := boxLattice B.b k p (List.mem_toFinset.mp hp)
    exact (hn ⟨(i,j),by simp [site,intR_real]⟩).elim
  simp_rw [← he]
  exact h.comp hf

end PlanarLJ.Spectral
