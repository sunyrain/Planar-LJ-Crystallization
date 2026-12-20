import CapChargeStar
import CapChargeTile
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


variable {X : Config ℝ} {Z : Layer} {M : Mesh} {f : Pt → ℝ} {L δ : ℝ}

namespace Charge

private theorem by_sector (hm : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hf : ∀ x, 0 ≤ f x) :
    gamma * (∑ x ∈ bad X, f x) ≤ vsum M.sectors (earned f) := by
  let B := (bad X).toList
  calc
    _ ≤ vsum B (fun x => vsum M.sectors (fun s => f x * due x s)) := by
      simp_rw [sum_mul]
      rw [← list_vsum,← List.sum_toFinset _ (Finset.nodup_toList _),
        Finset.toList_toFinset,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      rw [mul_comm gamma]
      exact mul_le_mul_of_nonneg_left (star hm hp hn hs hx) (hf x)
    _ = vsum M.sectors (fun s => vsum B (fun x => f x * due x s)) :=
      sum_switch B M.sectors (fun x s => f x * due x s)
    _ ≤ _ := by
      apply sumCompare
      intro s h
      rw [← list_vsum,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
      simp only [due,mul_ite,mul_zero,Finset.sum_ite_eq',earned]
      split
      · exact le_rfl
      exact mul_nonneg (hf _) (range _ (angles h)).1

/-- A test can be replaced by its value at each component's first site,
up to its oscillation at distances at most 4.20. -/
theorem weighted (hm : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup) (hs : Loose X)
    (hf : Weights f δ) :
    gamma * (∑ x ∈ bad X, f x) ≤
      ∑ i, ((M.draw X).part i).mass * (f ((M.draw X).part i).rep + δ) := by
  apply (by_sector hm hp hn hs hf.test).trans
  change vsum M.sectors (earned f) ≤ ∑ i, budget f δ (M.pieces.get i)
  rw [show (∑ i, budget f δ (M.pieces.get i)) = (M.pieces.map (budget f δ)).sum
    from Fin.sum_univ_fun_getElem M.pieces (budget f δ),← list_vsum,Mesh.sectors,
    Mesh.pieces,map_flat_sum,map_flat_sum,list_vsum,list_vsum]
  exact sumCompare _ _ _ fun t ht => tile hf (hm.triangles t ht)

end Charge

/-- The exact unscaled upper bound, including all hull sites. -/
theorem card_upper (hm : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup) (hs : Loose X) :
    gamma * ((bad X).card : ℝ) ≤ ∑ i, ((M.draw X).part i).mass := by
  have hf : Charge.Weights (fun _ => 1) 0 :=
    ⟨fun _ => zero_le_one,le_rfl,fun _ _ _ => by norm_num⟩
  simpa using Charge.weighted hm hp hn hs hf

/-- Localized defect count with exact coefficient and an error that
vanishes on constants. -/
theorem finite_upper (hm : M.Valid Z.X) (hp : M.Pointed Z.X) (hs : Loose Z.X)
    (hf : ∀ p, 0 ≤ f p) (hl : 0 ≤ L) (hL : ∀ p q, |f p - f q| ≤ L * dist p q) :
    gamma * count Z f ≤
      Z.ε * (∑ i, ((M.draw Z.X).part i).mass * f (Z.point ((M.draw Z.X).part i).rep)) +
      42/10 * L * Z.ε^2 * (∑ i, ((M.draw Z.X).part i).mass) := by
  let g := fun x => f (Z.point x)
  let e := 42/10 * L * Z.ε
  have he : Charge.Weights g e := by
    have hε := Z.pos
    refine ⟨fun _ => hf _,by unfold e; positivity,?_⟩
    intro a b h
    have hd := (step_dist Z a b).trans (mul_le_mul_of_nonneg_left h hε.le)
    have hh := (hL (Z.point a) (Z.point b)).trans (mul_le_mul_of_nonneg_left hd hl)
    unfold g e
    linarith only [(abs_le.mp hh).1]
  rw [count,mul_left_comm gamma]
  apply (mul_le_mul_of_nonneg_left (Charge.weighted hm hp Z.sep.1 hs he) Z.pos.le).trans
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  unfold g e
  exact le_of_eq (by ring)

end PlanarLJ.Cap.Count
