import CapChargeGood
import CapChargeAngle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


namespace Charge

variable {X : Config ℝ} {M : Mesh} {x r : Pt}

private theorem member {ι : Type} {L : List ι} {f : ι → ℝ} {i : ι}
    (hf : ∀ j ∈ L, 0 ≤ f j) (hi : i ∈ L) : f i ≤ vsum L f := by
  rw [← list_vsum]
  apply List.single_le_sum _ _ (List.mem_map_of_mem hi)
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  exact hf j hj

theorem due_nonneg (x : Pt) (s : Sector) (hs : s ∈ M.sectors) : 0 ≤ due x s := by
  unfold due
  split
  · exact (range s (angles hs)).1
  exact le_rfl

/-- If a bond is present and all sectors starting on a bond are
good, the good angles already cover a full turn. The two dart
permutations cancel the angular potentials, leaving the cut. -/
theorem bonded (hm : M.Valid X) (hp : M.Pointed X) (hx : x ∈ X)
    (hd : (x,r) ∈ darts X M.E) (hr : bond x r)
    (h : ∀ s ∈ M.sectors, x = s.x → bond s.x s.y → sound s) :
    vsum M.sectors (credit x) = 2 := by
  apply le_antisymm (credit_le hm hx)
  have hh := sumCompare M.sectors
    (fun s => level x r s.back - level x r s.out + seam x r s.back)
    (credit x) (fun s hs => local_credit hm hp hs hr (h s hs))
  rw [sum_add,sumSub,← sumMap M.sectors Sector.back (level x r),
    ← sumMap M.sectors Sector.out (level x r),← sumMap M.sectors Sector.back (seam x r),
    vsumPerm hm.fans.last,vsumPerm hm.fans.first,vsumPerm hm.fans.last,sub_self,zero_add] at hh
  have hz (d : Pt × Pt) (_ : d ∈ darts X M.E) : 0 ≤ seam x r d := by
    unfold seam
    split <;> norm_num
  apply le_trans _ hh
  simpa only [seam,↓reduceIte] using member hz hd

/-- If no incident ray is a bond, every angle pays proportionally.
This includes a single repeated ray at the end of a collinear mesh. -/
theorem unbonded (hm : M.Valid X) (hx : x ∈ X)
    (h : ¬∃ r, (x,r) ∈ darts X M.E ∧ bond x r) :
    vsum M.sectors (due x) = gamma := by
  have he (s : Sector) (hs : s ∈ M.sectors) : due x s = gamma/2 * s.weight x := by
    by_cases ha : x = s.x
    swap
    · simp [due,Sector.weight,ha]
    subst x
    have hb : ¬bond s.x s.y := fun hi => h ⟨s.y,
      hm.fans.first.mem_iff.mp (List.mem_map.mpr ⟨s,hs,rfl⟩),hi⟩
    have hc : ¬bond s.z s.x := fun hi => h ⟨s.z,
      hm.fans.last.mem_iff.mp (List.mem_map.mpr ⟨s,hs,rfl⟩),rev_bond hi⟩
    simp [due,bill,sound,Sector.weight,hb,hc]
  rw [vsumCongr M.sectors he,sum_mul,hm.fans.angle _ hx]
  ring

theorem star (hm : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup) (hs : Loose X)
    (hx : x ∈ bad X) : gamma ≤ vsum M.sectors (due x) := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  have ha' := List.mem_toFinset.mp ha
  by_cases he : ∃ r, (x,r) ∈ darts X M.E ∧ bond x r
  swap
  · exact (unbonded hm ha' he).ge
  obtain ⟨r,hd,hr⟩ := he
  by_contra! h
  apply hb
  rw [Complete,← credit_sum hm hp hn hs]
  apply bonded hm hp ha' hd hr
  intro s h₁ h₂ h₃
  by_contra hg
  have hh := (member (due_nonneg x) h₁).trans_lt h
  rw [due,if_pos h₂,bill,if_neg hg,if_pos h₃] at hh
  exact hh.false

end Charge

end PlanarLJ.Cap.Count
