import CapPolarOrder
import CapPolarSweep
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count.Polar
open Push Real Classical

variable {X : Config ℝ} {a b c n : Pt} {s : Sector} {M : Mesh} {α : ℝ}

def levels (X : Config ℝ) (a n b : Pt) :=
  insert (0:ℝ) (fall a n '' {c | c ∈ X ∧ bond a c ∧ angle a n b ≤ angle a n c})

def extension (X : Config ℝ) (a n b : Pt) := sSup (levels X a n b)

theorem levels_nonempty (X : Config ℝ) (a n b : Pt) : (levels X a n b).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem levels_le (X : Config ℝ) (a b : Pt) (hn : unit n) :
    2*1.02 ∈ upperBounds (levels X a n b) := by
  rintro t (rfl|⟨c,⟨_,hc,_⟩,rfl⟩)
  · norm_num
  exact (bounds hn hc).1.2

theorem extension_bounds (X : Config ℝ) (a b : Pt) (hn : unit n) :
    0 ≤ extension X a n b ∧ extension X a n b ≤ 2*1.02 :=
  ⟨le_csSup ⟨_,levels_le X a b hn⟩ (Or.inl rfl),
    csSup_le (levels_nonempty _ _ _ _) (levels_le X a b hn)⟩

theorem extension_anti (X : Config ℝ) (hn : unit n) (hl : angle a n b ≤ angle a n c) :
    extension X a n c ≤ extension X a n b := by
  apply csSup_le_csSup ⟨_,levels_le X a b hn⟩ (levels_nonempty X a n c)
  rintro t (h|⟨d,⟨hd,had,hcd⟩,rfl⟩)
  · exact Or.inl h
  exact Or.inr ⟨d,⟨hd,had,hl.trans hcd⟩,rfl⟩

theorem extension_bond (hx : Loose X) (hn : unit n) (hi : b ∈ X) (hb : bond a b) :
    extension X a n b = fall a n b := by
  refine le_antisymm (csSup_le (levels_nonempty X a n b) ?_)
    (le_csSup ⟨_,levels_le X a b hn⟩ (Or.inr ⟨b,⟨hi,hb,le_rfl⟩,rfl⟩))
  rintro t (rfl|⟨c,⟨hj,hc,hl⟩,rfl⟩)
  · exact (bounds hn hb).1.1
  exact (descending hx hn hi hj hb hc hl).1

def slope (a : Pt) (P : Pt → ℝ) (s : Sector) :=
  if a = s.x then P s.y - P s.z else 0

/-- The angle charge makes the decreasing potential periodic, with a
single jump of size 2R at the cut ray. -/
def budget (X : Config ℝ) (a n : Pt) (s : Sector) :=
  1.02 * Sector.weight a s +
    slope a (fun b => extension X a n b + 1.02 * (angle a n b / π)) s

theorem budget_nonneg (X : Config ℝ) (a : Pt) (hn : unit n) (hs : Sweeps s) :
    0 ≤ budget X a n s := by
  unfold budget Sector.weight slope
  by_cases h : a = s.x
  · subst a
    rw [if_pos rfl,if_pos rfl]
    rcases sweep_cost hn hs with ⟨hd,hl⟩|hd
    · linarith only [hd,extension_anti X hn hl]
    linarith only [hd,(extension_bounds X s.x s.y hn).1,(extension_bounds X s.x s.z hn).2]
  rw [if_neg h,if_neg h,mul_zero,zero_add]

theorem budget_bond (hx : Loose X) (a : Pt) (hn : unit n) (hs : Sweeps s)
    (hi : s.y ∈ X) (hj : s.z ∈ X) (hb : bond s.x s.y) (hc : bond s.x s.z) :
    slope a (project a n) s ≤ budget X a n s := by
  unfold budget Sector.weight slope
  by_cases h : a = s.x
  · subst a
    simp only [if_true,extension_bond hx hn hi hb,extension_bond hx hn hj hc]
    rcases sweep_cost hn hs with ⟨hd,hl⟩|hd
    · linarith only [hd,(descending hx hn hi hj hb hc hl).2]
    linarith only [hd,(bounds hn hb).2.1,(bounds hn hc).2.2]
  simp only [if_neg h,mul_zero,zero_add,le_refl]

theorem cancel (hm : M.Valid X) (a : Pt) (P : Pt → ℝ) :
    vsum M.sectors (slope a P) = 0 := by
  let f := fun t : Pt × Pt => if a = t.1 then P t.2 else 0
  have he : slope a P = fun s => f s.out - f s.back := by
    ext s
    by_cases h : a = s.x <;> simp [f,Sector.out,Sector.back,slope,h]
  rw [he,sumSub,← sumMap M.sectors Sector.out f,← sumMap M.sectors Sector.back f,
    vsumPerm hm.fans.first,vsumPerm hm.fans.last,sub_self]

theorem total_budget (hm : M.Valid X) (ha : a ∈ X) (n : Pt) :
    vsum M.sectors (budget X a n) = 2 * 1.02 := by
  unfold budget
  rw [sum_add,cancel hm,sum_mul,hm.fans.angle a ha]
  ring

end PlanarLJ.Cap.Count.Polar
