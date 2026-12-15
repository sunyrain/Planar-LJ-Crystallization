import LJ.SecondTail
/-! Full frozen rows, including the interactions with the prescribed
exterior. The total missing interaction is estimated by counting the
starts of a bond of each given displacement. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def crossingCost (B : Bulk R) (ν x p : P R) :=
  if -dot p ν ≤ dot x ν then frozenWeight B p else 0

def outgoingCost (B : Bulk R) (ν p : P R) :=
  if 0 < dot p ν then dot p ν*frozenWeight B p else 0

def FrozenList (B : Bulk R) (ν : P R) (l : R) (X : Config R) :=
  ∀ y, y ∈ X ↔ inSquare ν l y ∧ referenceSite B ν y

theorem missingAtOne {B : Bulk R} {ν x p : P R} (l : R) :
    let y := plusP x p
    (if inSquare ν l y ∧ dot y ν < 0 then pair B x y else 0) +
    (if dot y ν < 0 ∧ ¬inSquare ν l y then pair B x y else 0) ≤
    pair B x y + crossingCost B ν x p := by
  dsimp only
  have h : dot (plusP x p) ν = dot x ν + dot p ν := by simp only [dot,plusP]; grind
  have h1 : -frozenWeight B p ≤ pair B x (plusP x p) := by
    unfold pair
    split
    · have := weightNonneg B p; grind
    · rw [plusDist]
      exact (Compact.absBounds _).1
  unfold crossingCost
  split <;> split <;> split <;> grind

theorem missingRow {B : Bulk R} (hb : B.correct) {ν : P R} {l : R} {X : Config R}
    (hn : X.Nodup) (hf : FrozenList B ν l X) {x : P R} (hx : x ∈ X) (j : Nat) :
    Eventually (fun k => vsum X (pair B x) + outsideSum B ν l x k - 2*eStar B ≤
      4*err j + vsum (latticeBox B.b j) (crossingCost B ν x)) := by
  let Y := (latticeBox B.b j).map (plusP x)
  let Cond := fun y => inSquare ν l y ∧ dot y ν < 0
  let F := fun y => if Cond y then pair B x y else 0
  let G := fun y => if dot y ν < 0 ∧ ¬inSquare ν l y then pair B x y else 0
  have hy : Y.Nodup := plusNodup x (latticeNodup hb.1 j)
  have hx' := referenceLattice ((hf x).mp hx).2
  have hlat : ∀ y ∈ Y, latticeMember B.b y := by
    intro y hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact latticeToBox (latticePlus hx' (boxLattice _ _ _ hp))
  obtain ⟨m,hm⟩ := finiteCutoff Y hlat
  refine ⟨m,?_⟩
  intro k hk
  have h1 : vsum X (pair B x) ≤ vsum Y F := by
    have he : vsum Y F = vsum (Y.filter fun y => @decide (Cond y) (Classical.propDecidable _)) (pair B x) := by
      refine Eq.trans ?_ (sumFiltered Y (pair B x) Cond)
      apply vsumCongr; intro y _
      unfold F; split <;> grind
    rw [he]
    apply nonposSubset _ _ _ (List.Nodup.sublist List.filter_sublist hy)
    · intro y h
      obtain ⟨h',h''⟩ := List.mem_filter.mp h
      have hcd : Cond y := @_root_.of_decide_eq_true _ (Classical.propDecidable _) h''
      obtain ⟨hs,hd⟩ := hcd
      exact (hf y).mpr ⟨hs,hlat y h',hd⟩
    · exact fun y h => latticeAttract hb hx' (referenceLattice ((hf _).mp h).2)
  have h2 : outsideSum B ν l x k ≤ vsum Y G := by
    apply nonposSubset _ Y G hy (hm k hk)
    intro y h
    unfold G
    split
    · exact latticeAttract hb hx' (boxLattice _ _ _ h)
    · exact le_refl _
  have h3 : vsum Y F + vsum Y G ≤
      vsum Y (pair B x) + vsum (latticeBox B.b j) (crossingCost B ν x) := by
    unfold Y
    rw [sumMap,sumMap,sumMap,← sum_add,← sum_add]
    apply sumCompare
    intro p _
    have h := missingAtOne (B := B) (ν := ν) (x := x) (p := p) l
    unfold F G Cond
    dsimp only at h
    split <;> grind
  have h4 : vsum Y (pair B x) - 2*eStar B ≤ 4*err j := by
    unfold Y; rw [translatedRow]; exact rowError hb j
  grind

theorem countMissing {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} (hl : 0 < l) {X : Config R} (hn : X.Nodup) (hf : FrozenList B ν l X)
    {p : P R} (hp : Lattice B.b p) :
    B.b*vsum X (fun x => crossingCost B ν x p) ≤ l*outgoingCost B ν p+2*squareMoment B p := by
  unfold crossingCost
  by_cases hd : 0 < dot p ν
  · let Y := X.filter (fun x => decide (-dot p ν ≤ dot x ν))
    have hh : ∀ x ∈ Y, starts B.b p ν x ∧ inSquare ν l x := by
      intro x hx
      obtain ⟨hm,h⟩ := List.mem_filter.mp hx
      obtain ⟨hi,hr⟩ := (hf _).mp hm
      exact ⟨⟨referenceLattice hr,of_decide_eq_true h,hr.2⟩,hi⟩
    have h1 := startCount hb hp hu hl hd (List.Nodup.sublist List.filter_sublist hn) hh
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (weightNonneg B p)
    rw [sumFiltered X (fun _ => frozenWeight B p) (fun x => -dot p ν ≤ dot x ν),
      sumConst,outgoingCost,if_pos hd,squareMoment]
    unfold Y at h2; grind
  · have he : vsum X (fun x => if -dot p ν ≤ dot x ν then frozenWeight B p else 0) = 0 := by
      refine Eq.trans ?_ (sum_zero X)
      apply vsumCongr; intro x hx
      have := ((hf x).mp hx).2.2
      rw [if_neg (by grind)]
    rw [he,outgoingCost,if_neg hd]
    have := squareMomentNonneg B p
    grind

end
end PlanarLJ.Analysis
