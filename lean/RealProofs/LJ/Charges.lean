import LJ.Outliers

/-! A local loss count using a closed diameter disc. No trigonometric
bounds and no choice of diagonals are needed. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def short (x y : P R) := (100:R)^2*d2 x y ≤ 131^2

def Gabriel (X : Config R) (x y : P R) : Prop :=
  x ≠ y ∧ short x y ∧
    ∀ z ∈ X, z ≠ x → z ≠ y → d2 x y < d2 x z + d2 y z

def Hit (x y z : P R) : Prop :=
  z ≠ x ∧ z ≠ y ∧ short x y ∧ d2 x z ≤ d2 y z ∧ d2 x z + d2 y z ≤ d2 x y

theorem hitEdge {X : Config R} (hs : Loose X) {x y z : P R} (hx : x ∈ X) (hz : z ∈ X)
    (h : Hit x y z) : Gabriel X x z := by
  obtain ⟨hn,_,h1,h2,h3⟩ := h
  unfold short at h1
  refine ⟨Ne.symm hn,by unfold short; grind,?_⟩
  intro b hb h4 h5
  have := hs x hx b hb (Ne.symm h4)
  have := hs z hz b hb (Ne.symm h5)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem localFrame (x z y w : P R) :
    (sideTest x y z-sideTest x w z)^2 + (turn z x y-turn z x w)^2 =
      d2 x z*d2 y w := by
  unfold sideTest turn cross d2 norm2 dot csub
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem gramDet (x y z : P R) :
    (sideTest x y z)^2 + (turn z x y)^2 = d2 x z*d2 y z := by
  unfold sideTest turn cross d2 norm2 dot csub
  simp only
  grind

theorem hitWindow {X : Config R} (hs : Loose X) {x y z : P R} (hx : x ∈ X)
    (hy : y ∈ X) (hz : z ∈ X) (h : Hit x y z) :
    (-13 ≤ 100*sideTest x y z ∧ sideTest x y z ≤ 0) ∧
    ((-10 ≤ 10*turn z x y ∧ 10*turn z x y ≤ -7) ∨
     (7 ≤ 10*turn z x y ∧ 10*turn z x y ≤ 10)) := by
  obtain ⟨hn,hn',h1,h2,h3⟩ := h
  have h4 := hs x hx z hz (Ne.symm hn)
  have h5 := hs y hy z hz (Ne.symm hn')
  unfold short at h1
  have h6 := sideFormula x y z
  have h7 := gramDet x y z
  have h8 : -13 ≤ 100*sideTest x y z ∧ sideTest x y z ≤ 0 := by grind
  have h9 := OrderedRing.mul_nonneg (by grind : 0 ≤ 13+100*sideTest x y z)
    (by grind : 0 ≤ -sideTest x y z)
  have h10 := OrderedRing.mul_nonneg (by grind : 0 ≤ 100*d2 x z-73)
    (by grind : 0 ≤ 100*d2 y z-73)
  have h11 : 5329 ≤ 10000*(d2 x z*d2 y z) := by grind
  have h12 := OrderedRing.mul_nonneg (by grind : 0 ≤ 1-d2 x z) (by grind : 0 ≤ d2 y z)
  have h13 := OrderedRing.sq_nonneg (a := sideTest x y z)
  have h14 : 49 ≤ 100*(turn z x y)^2 ∧ (turn z x y)^2 ≤ 1 := by
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ 13+100*sideTest x y z)
      (by grind : 0 ≤ 13-100*sideTest x y z)
    grind
  have h15 := coordBound (a := turn z x y) (by grind : (0:R) ≤ 1) (by grind)
  refine ⟨h8,?_⟩
  by_cases h16 : 10*turn z x y ≤ -7
  · exact Or.inl (by grind)
  right
  by_cases h17 : 7 ≤ 10*turn z x y
  · grind
  have := OrderedRing.mul_pos (by grind : 0 < 7+10*turn z x y) (by grind : 0 < 7-10*turn z x y)
  grind

theorem onePerSide {X : Config R} (hs : Loose X) {x y w z : P R}
    (hx : x ∈ X) (hy : y ∈ X) (hw : w ∈ X) (hz : z ∈ X)
    (h : Hit x y z) (h' : Hit x w z) (he : (0 ≤ turn z x y) ↔ (0 ≤ turn z x w)) :
    y = w := by
  apply Classical.byContradiction
  intro hn
  have h1 := hitWindow hs hx hy hz h
  have h2 := hitWindow hs hx hw hz h'
  have h3 := localFrame x z y w
  have h4 := hs y hy w hw hn
  have h5 := hs x hx z hz (Ne.symm h.1)
  have h6 := OrderedRing.mul_nonneg (by grind : 0 ≤ 100*d2 x z-73)
    (by grind : 0 ≤ 100*d2 y w-73)
  let p := sideTest x y z-sideTest x w z
  let q := turn z x y-turn z x w
  have h7 := OrderedRing.mul_nonneg (by unfold p; grind : 0 ≤ 13+100*p)
    (by unfold p; grind : 0 ≤ 13-100*p)
  have h8 := OrderedRing.mul_nonneg (by unfold q; grind : 0 ≤ 3+10*q)
    (by unfold q; grind : 0 ≤ 3-10*q)
  unfold p at h7
  unfold q at h8
  grind

theorem uniqueSum {P : PlanarLJ.Model.P R → Prop} {Y : Config R} (hn : Y.Nodup)
    (hp : ∀ a ∈ Y, ∀ b ∈ Y, P a → P b → a = b) :
    vsum Y (fun a => (ind (P a):R)) ≤ 1 := by
  by_cases h : ∃ a ∈ Y, P a
  · obtain ⟨a,ha,ha'⟩ := h
    obtain ⟨Z,he⟩ := permSite ha
    have h1 := (List.nodup_cons.mp (he.nodup hn)).1
    have h2 : vsum Z (fun z => (ind (P z):R)) = 0 := by
      apply Eq.trans _ (sum_zero Z)
      apply vsumCongr
      intro z hz
      have h3 : ¬ P z := fun hh => h1
        ((hp a ha z (he.mem_iff.mpr (List.mem_cons_of_mem _ hz)) ha' hh).symm ▸ hz)
      rw [ind,if_neg h3]
    rw [vsumPerm he]
    change ind (P a) + vsum Z (fun z => ind (P z)) ≤ (1:R)
    rw [h2,ind,if_pos ha']
    grind
  · have hh : vsum Y (fun z => (ind (P z):R)) = 0 := by
      apply Eq.trans _ (sum_zero Y)
      apply vsumCongr
      intro z hz
      rw [ind,if_neg (show ¬P z from fun h' => h ⟨z,hz,h'⟩)]
    rw [hh]
    grind


theorem countHits {X : Config R} (hn : X.Nodup) (hs : Loose X) {x z : P R}
    (hx : x ∈ X) (hz : z ∈ X) : vsum X (fun y => (ind (Hit x y z):R)) ≤ 2 := by
  let f := fun y => Hit x y z ∧ 0 ≤ turn z x y
  let g := fun y => Hit x y z ∧ ¬0 ≤ turn z x y
  have h1 := uniqueSum (P := f) hn (by
    intro a ha b hb h h'
    exact onePerSide hs hx ha hb hz h.1 h'.1 (iff_of_true h.2 h'.2))
  have h2 := uniqueSum (P := g) hn (by
    intro a ha b hb h h'
    exact onePerSide hs hx ha hb hz h.1 h'.1 (iff_of_false h.2 h'.2))
  have h3 : vsum X (fun y => (ind (Hit x y z):R)) =
      vsum X (fun y => (ind (f y):R) + ind (g y)) := by
    apply vsumCongr
    intro y _
    unfold f g ind
    split <;> split <;> split <;> grind
  rw [h3,sum_add]
  grind

def penal (root : R → R) (t : R) : R := (root t-1)^2 / t^4

theorem penalNonneg (root : R → R) {t : R} (ht : 0 < t) : 0 ≤ penal root t := by
  apply posCancel (fourthPos ht)
  rw [penal,divCancel _ _ (fourthPos ht)]
  have := OrderedRing.sq_nonneg (a := root t-1)
  grind

theorem penalDown {root : R → R} (hr : RealField R root) {t u : R}
    (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 1) : penal root u ≤ penal root t := by
  have hp : 0 < u := by grind
  have h1 := (hr.2.2.1 _ (Preorder.le_of_lt ht)).2
  have h2 := (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  have h3 := rootPos hr ht
  have h4 := rootPos hr hp
  have h5 : root t ≤ root u := by
    apply posCancel (by grind : 0 < root t+root u)
    grind
  have h6 : root u ≤ 1 := by
    apply posCancel (by grind : 0 < root u+1)
    grind
  have h7 := squareMono (by grind : 0 ≤ 1-root u) (by grind : 1-root u ≤ 1-root t)
  have h8 := squareMono (Preorder.le_of_lt (OrderedRing.mul_pos ht ht))
    (squareMono (Preorder.le_of_lt ht) htu)
  have h9 := OrderedRing.mul_le_mul_of_nonneg_right h8 (penalNonneg root hp)
  apply posCancel (fourthPos ht)
  have h10 : t^4*penal root t = (root t-1)^2 := divCancel _ _ (fourthPos ht)
  have h11 : u^4*penal root u = (root u-1)^2 := divCancel _ _ (fourthPos hp)
  clear h1 h2 h3 h4 h5 h6
  rw [show t*t*(t*t) = t^4 by grind,show u*u*(u*u) = u^4 by grind,h11] at h9
  rw [h10]
  exact le_trans h9 (by grind)

def edgeWeight (X : Config R) (x z : P R) : R := ind (Gabriel X x z)
def reserve (root : R → R) (X : Config R) (x z : P R) : R :=
  if Gabriel X x z then penal root (d2 x z) else 0

def debit (root : R → R) (X : Config R) (x y : P R) : R :=
  vsum X (fun z => reserve root X x z * ind (Hit x y z))

theorem reservePos (root : R → R) (X : Config R) (x z : P R) : 0 ≤ reserve root X x z := by
  unfold reserve
  split
  · rename_i h
    exact penalNonneg root (squarePos x z h.1)
  exact le_refl _

theorem debitPos (root : R → R) (X : Config R) (x y : P R) : 0 ≤ debit root X x y := by
  rw [← sum_zero X]
  apply sumCompare
  intro z _
  exact OrderedRing.mul_nonneg (reservePos _ _ _ _) (by unfold ind; split <;> grind)

theorem debitAt {X : Config R} (hs : Loose X) {x y z : P R} (hx : x ∈ X)
    (hz : z ∈ X) (h : Hit x y z) (root : R → R) :
    penal root (d2 x z) ≤ debit root X x y := by
  obtain ⟨Y,hY⟩ := permSite hz
  let f := fun w => reserve root X x w * ind (Hit x y w)
  have hh : 0 ≤ vsum Y f := by
    rw [← sum_zero Y]
    apply sumCompare
    intro p _
    exact OrderedRing.mul_nonneg (reservePos _ _ _ _) (by unfold ind; split <;> grind)
  have h1 : f z = penal root (d2 x z) := by
    unfold f
    rw [reserve,if_pos (hitEdge hs hx hz h),ind,if_pos h]
    grind
  change _ ≤ vsum X f
  rw [vsumPerm hY]
  change _ ≤ f z + vsum Y f
  grind

theorem debitRow {X : Config R} (hn : X.Nodup) (hs : Loose X) {x : P R}
    (hx : x ∈ X) (root : R → R) :
    vsum X (debit root X x) ≤ 2*vsum X (reserve root X x) := by
  unfold debit
  rw [sum_switch,← sum_mul]
  apply sumCompare
  intro z hz
  rw [sum_mul]
  have := OrderedRing.mul_le_mul_of_nonneg_left (countHits hn hs hx hz) (reservePos root X x z)
  grind

end
end PlanarLJ.Analysis
