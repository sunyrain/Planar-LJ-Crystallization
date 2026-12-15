import LJ.Charges

/-! From the pointwise comparison in (3) to a global finite lower
bound. Only the short edges with strictly empty closed diameter discs
are used. The graph edge count and the comparison kernel are inputs. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Dcost : R := 445/1000

def total2 (X : Config R) (f : P R → P R → R) : R := vsum X (fun x => vsum X (f x))

def EdgeCount (R : Type) [Field R] [LE R] [LT R] : Prop :=
  ∀ X : Config R, X.Nodup → Loose X → total2 X (edgeWeight X) ≤ 6*natR X.length

/-- Only the constant-vector quadratic form is used here. No spectral
assertion is included as a theorem. The kernel must still be supplied. -/
structure Comparison (B : Bulk R) (root : R → R) where
  K : P R → P R → R
  positive : ∀ X : Config R, X.Nodup → 0 ≤ total2 X K
  diagonal : ∀ x, K x x = -2*eStar B-6*Dcost
  first : ∀ x y, 855^2 ≤ (1000:R)^2*d2 x y → short x y →
    36*penal root (d2 x y) ≤ Dcost+pair B x y-K x y
  nextBand : ∀ x y, 12091^2 ≤ (10000:R)^2*d2 x y → short x y →
    -penal root (d2 x y/2) ≤ pair B x y-K x y
  far : ∀ x y, 131^2 ≤ (100:R)^2*d2 x y → K x y ≤ pair B x y

theorem Dpos : 0 < (Dcost : R) := by
  have := divCancel (445:R) 1000 (by grind)
  unfold Dcost
  grind

theorem blockedShort {X : Config R} {x y : P R} (hn : x ≠ y) (hl : short x y)
    (hg : ¬Gabriel X x y) : ∃ z ∈ X, Hit x y z ∨ Hit y x z := by
  apply Classical.byContradiction
  intro hh
  apply hg
  refine ⟨hn,hl,?_⟩
  intro z hz h1 h2
  apply Classical.byContradiction
  intro h
  apply hh
  by_cases hv : d2 x z ≤ d2 y z
  · exact ⟨z,hz,Or.inl ⟨h1,h2,hl,hv,by grind⟩⟩
  have hl' : short y x := by unfold short; rw [distSymm]; exact hl
  exact ⟨z,hz,Or.inr ⟨h2,h1,hl',by grind,by rw [distSymm y x]; grind⟩⟩

theorem debitCover {root : R → R} (hr : RealField R root)
    {X : Config R} (hs : Loose X) {x y z : P R} (hx : x ∈ X) (hy : y ∈ X)
    (hz : z ∈ X) (h : Hit x y z) :
    12091^2 ≤ (10000:R)^2*d2 x y ∧ penal root (d2 x y/2) ≤ debit root X x y := by
  have he := debitAt hs hx hz h root
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  unfold short at h3
  have := hs x hx z hz (Ne.symm h1)
  have := hs y hy z hz (Ne.symm h2)
  have := twiceHalf (d2 x y)
  exact ⟨by grind,le_trans (penalDown hr (squarePos _ _ (Ne.symm h1)) (by grind) (by grind)) he⟩

def diagPay (B : Bulk R) (x y : P R) : R :=
  if x = y then 2*eStar B + 6*Dcost else 0

theorem pointwiseBalance {root : R → R} (hr : RealField R root)
    {B : Bulk R} (k : Comparison B root) {X : Config R} (hs : Loose X)
    {x y : P R} (hx : x ∈ X) (hy : y ∈ X) :
    k.K x y + diagPay B x y + 36*reserve root X x y ≤
      pair B x y + Dcost*edgeWeight X x y + debit root X x y + debit root X y x := by
  have h0 := debitPos root X x y
  have h1 := debitPos root X y x
  unfold edgeWeight ind reserve diagPay
  by_cases hn : x = y
  · subst y
    have hh : ¬Gabriel X x x := fun h => h.1 rfl
    rw [k.diagonal,pair,if_pos rfl,if_pos rfl,if_neg hh,if_neg hh]
    grind
  rw [if_neg hn]
  by_cases hg : Gabriel X x y
  · have h2 := k.first x y (hs x hx y hy hn) hg.2.1
    rw [if_pos hg,if_pos hg]
    grind
  rw [if_neg hg,if_neg hg]
  by_cases hl : short x y
  · obtain ⟨z,hz,h|h⟩ := blockedShort hn hl hg
    · obtain ⟨hd,hc⟩ := debitCover hr hs hx hy hz h
      have := k.nextBand x y hd hl
      grind
    · obtain ⟨hd,hc⟩ := debitCover hr hs hy hx hz h
      rw [distSymm y x] at hd hc
      have := k.nextBand x y hd hl
      grind
  unfold short at hl
  have := k.far x y (by grind)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem diagRow (B : Bulk R) {X : Config R} (hn : X.Nodup) {x : P R} (hx : x ∈ X) :
    vsum X (diagPay B x) = 2*eStar B + 6*Dcost := by
  obtain ⟨Y,h⟩ := permSite hx
  have hn' := (List.nodup_cons.mp (h.nodup hn)).1
  have he : vsum Y (diagPay B x) = 0 := by
    apply Eq.trans _ (show vsum Y (fun _ => (0:R)) = 0 by rw [sumConst]; grind)
    apply vsumCongr
    intro y hy
    rw [diagPay,if_neg (show x ≠ y from fun he => hn' (he.symm ▸ hy))]
  rw [vsumPerm h]
  change diagPay B x x + vsum Y (diagPay B x) = _
  rw [he,diagPay,if_pos rfl]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem diagTotal (B : Bulk R) {X : Config R} (hn : X.Nodup) :
    total2 X (diagPay B) = natR X.length*(2*eStar B+6*Dcost) := by
  rw [← sumConst]
  exact vsumCongr X (fun _ hx => diagRow B hn hx)

theorem lossTotal {X : Config R} (hn : X.Nodup) (hs : Loose X) (root : R → R) :
    total2 X (debit root X) ≤ 2*total2 X (reserve root X) := by
  unfold total2
  rw [← sum_mul]
  exact sumCompare _ _ _ (fun x hx => debitRow hn hs hx root)

theorem reducedDefectBound {root : R → R} (hr : RealField R root)
    {B : Bulk R} (k : Comparison B root) {X : Config R} (hn : X.Nodup) (hs : Loose X) :
    total2 X k.K + Dcost*(6*natR X.length-total2 X (edgeWeight X)) +
      32*total2 X (reserve root X) ≤ 2*(energy B X-natR X.length*eStar B) := by
  have h : vsum X (fun x => vsum X (fun y =>
      k.K x y + diagPay B x y + 36*reserve root X x y)) ≤
      vsum X (fun x => vsum X (fun y =>
      pair B x y + Dcost*edgeWeight X x y + debit root X x y + debit root X y x)) := by
    apply sumCompare
    intro x hx
    exact sumCompare _ _ _ (fun y hy => pointwiseBalance hr k hs hx hy)
  simp only [sum_add,sum_mul] at h
  have h1 := sum_switch X X (debit root X)
  have h2 := diagTotal B hn
  have h3 := lossTotal hn hs root
  unfold total2 at *
  unfold energy
  have h4 := twiceHalf (vsum X (fun x => vsum X (pair B x)))
  grind

theorem separatedByComparison {root : R → R} (hr : RealField R root)
    {B : Bulk R} (k : Comparison B root) (hc : EdgeCount R) : separatedBulk B := by
  intro X hn hs
  have h1 := k.positive X hn
  have h2 := hc X hn hs
  have h3 := OrderedRing.mul_nonneg (Preorder.le_of_lt (Dpos (R := R)))
    (by grind : 0 ≤ 6*natR X.length-total2 X (edgeWeight X))
  have h4 : 0 ≤ total2 X (reserve root X) := by
    rw [← sum_zero X]
    apply sumCompare
    intro x _
    rw [← sum_zero X]
    exact sumCompare X _ _ (fun y _ => reservePos root X x y)
  have := reducedDefectBound hr k hn hs
  grind

end
end PlanarLJ.Analysis
