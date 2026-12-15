import LJ.Certificates

/-! A short independent certificate for the strict interval of the lattice
quotient used in Appendices A and B. It does not rely on input enclosures. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem exactBoxes :
    tot 22 (low 3 (10^12)) = 6375873380172 ∧
    tot 22 (high 3 (10^12)) = 6375873382196 ∧
    tot 22 (low 6 (10^12)) = 6009813927732 ∧
    tot 22 (high 6 (10^12)) = 6009813929756 := by decide +kernel

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem nr22 : (natR 22:R) = 22 := by
  rw [show 22 = 2*10+2 by decide,natAdd,natMul,nrTen,nr2]
  grind

theorem tightPoint {b : R} (hb : 4*b*b = 3) {k : Nat} (hk : 22 ≤ k) {q : Nat} {c : R}
    (hq : (q = 3 ∧ c = 1) ∨ (q = 6 ∧ c = 10000000)) (p : P R) (hm : p ∈ shell b k) :
    (natR (k+1))^6 * (c*zterm q p) ≤ 8 := by
  have h := weightSix hb k p hm
  rcases hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · grind
  have h1 := shellLower hb k p hm
  have ht := natOrder (R := R) hk
  rw [nr22] at ht
  have h2 := squareMono (by grind : (0:R) ≤ 23)
    (by rw [embedSucc]; grind : 23 ≤ (natR (k+1):R))
  have h3 := cubeMono (by grind : (0:R) ≤ 250) (by grind : 250 ≤ norm2 p)
  have h4 := cubePos (by grind : 0 < norm2 p)
  have h5 := OrderedRing.mul_pos h4 h4
  have h6 : 0 < (norm2 p)^6 := by grind
  have hn : p ≠ origin := by
    intro he
    rw [he] at h1
    change _ ≤ 2*((0:R)*0+0*0) at h1
    grind
  have hh : 10000000*zterm 6 p ≤ zterm 3 p := by
    rw [zterm,if_neg hn,zterm,if_neg hn]
    apply posCancel h6
    have := divCancel 1 _ h6
    have := congrArg (fun t => (norm2 p)^3*t) (divCancel 1 _ h4)
    grind
  have hs : 0 ≤ (natR (k+1):R)^6 := by
    have := OrderedRing.sq_nonneg (a := (natR (k+1):R)^3)
    grind
  exact le_trans (OrderedRing.mul_le_mul_of_nonneg_left hh hs) h

theorem fourthPos {x : R} (hx : 0 < x) : 0 < x^4 := by
  have := OrderedRing.mul_pos (cubePos hx) hx
  grind

theorem fourthTelescope {t a : R} (ht : 0 < t) (h : (t+1)^6 * a ≤ 8*(8*(t+1))) :
    a + 16/(t+1)^4 ≤ 16/t^4 := by
  have hp : 0 < t+1 := by grind
  have h1 : (t+1)^5 * a ≤ 64 := by apply posCancel hp; grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (Preorder.le_of_lt (fourthPos ht))
  have h3 := OrderedRing.mul_pos ht ht
  have h4 := cubePos ht
  have h5 := congrArg (fun u => (t+1)^5*u) (divCancel 16 _ (fourthPos ht))
  have h6 := congrArg (fun u => (t+1)*t^4*u) (divCancel 16 _ (fourthPos hp))
  apply posCancel (OrderedRing.mul_pos (fourthPos ht) (OrderedRing.mul_pos (fourthPos hp) hp))
  grind

theorem tightPartial {b : R} (hb : 4*b*b = 3) {q : Nat} {c : R}
    (hq : (q = 3 ∧ c = 1) ∨ (q = 6 ∧ c = 10000000)) {n : Nat} (hn : 22 ≤ n) :
    c*Zsum b q n + 16/(natR n)^4 ≤ c*Zsum b q 22 + 16/22^4 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hh : 22 ≤ k
    · have h := ih hh
      have hu := sumUpperScaled (shell b k) (fun p => c*zterm q p) (natR (k+1)^6)
        8 (tightPoint hb hh hq)
      rw [shellLength,embedEight,embedSucc,sum_mul] at hu
      have ha := fourthTelescope (natPos (by omega : 0 < k)) hu
      have he : Zsum b q (k+1) = vsum (shell b k) (zterm q) + Zsum b q k := by
        unfold Zsum
        rw [latticeBox,appendSum]
      rw [he,embedSucc]
      grind
    · have he : k+1 = 22 := by omega
      rw [he,nr22]
      exact le_refl _

theorem tightTail {b u : R} (hb : 4*b*b = 3) {q : Nat} {c : R}
    (hq : (q = 3 ∧ c = 1) ∨ (q = 6 ∧ c = 10000000)) (hl : limit (Zsum b q) u) :
    c*u ≤ c*Zsum b q 22 + 16/22^4 := by
  have hp : 0 < c := by grind
  apply Classical.byContradiction
  intro hn
  let gap := c*u-(c*Zsum b q 22 + 16/22^4)
  have hg : 0 < gap := by unfold gap; grind
  have he : c*(gap/c) = gap := divCancel _ _ hp
  have hd : 0 < gap/c := by
    apply Classical.byContradiction
    intro h
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (by grind : gap/c ≤ 0) (Preorder.le_of_lt hp)
    grind
  obtain ⟨k,hk⟩ := hl _ hd
  have h1 := close_lower (hk (k+22) (by omega))
  have h2 := tightPartial hb hq (by omega : 22 ≤ k+22)
  have h3 := OrderedRing.mul_pos hp (show 0 < Zsum b q (k+22)-(u-gap/c) by grind)
  have ht := fourthPos (natPos (R := R) (by omega : 0 < k+22))
  have h4 : 0 ≤ 16/(natR (k+22):R)^4 := by apply posCancel ht; rw [divCancel _ _ ht]; grind
  unfold gap at *
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem nr1061 : (natR 1061:R) = 1061 := by
  have hn : (natR 6:R) = 6 := by rw [show 6 = 2*3 by decide,natMul,nr2,nr3]; grind
  rw [show 1061 = 10^3+6*10+1 by decide,embedSucc,natAdd,show 60 = 6*10 by decide,natMul,natPower,nrTen,hn]
  grind

theorem ratioMargins {b : R} (hb : 4*b*b = 3)
    {l3 u3 l6 u6 T : Nat} (ht : 0 < T)
    (hh : tot 22 (low 3 T) = l3 ∧ tot 22 (high 3 T) = u3 ∧
      tot 22 (low 6 T) = l6 ∧ tot 22 (high 6 T) = u6)
    (hL : 10*(106091*u6)+T ≤ 10*(100000*l3))
    (hU : 10*(10^3*u3)+2*2*T ≤ 10*(1061*l6)) :
    10*(106091*Zsum b 6 22) + 1 ≤ 10*(100000*Zsum b 3 22) ∧
    10*(1000*Zsum b 3 22) + 4 ≤ 10*(1061*Zsum b 6 22) := by
  have ⟨h1,h2,h3,h4⟩ := hh
  have ⟨a1,a2⟩ := encloseBox hb 22 3 T
  have ⟨a3,a4⟩ := encloseBox hb 22 6 T
  rw [h1] at a1
  rw [h2] at a2
  rw [h3] at a3
  rw [h4] at a4
  have v1 := natOrder (R := R) hL
  have v2 := natOrder (R := R) hU
  simp only [natAdd,natMul,natPower,nr2,nrTen,nr106091,nr1061,nr100000] at v1 v2
  constructor <;> apply posCancel (natPos ht) <;> grind

theorem strictRatio {B : Bulk R} (hb : B.correct) :
    106091 < 100000*alpha B ∧ 1000*alpha B < 1061 := by
  have ⟨h1,h2⟩ := ratioMargins hb.2.1 (by decide : 0 < 10^12) exactBoxes (by decide) (by decide)
  have h3 := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 22).1
  have h4 := (Zinterval hb.2.1 (Or.inr rfl) hb.2.2.2.2.2 22).1
  have h5 := tightTail hb.2.1 (Or.inl ⟨rfl,rfl⟩) hb.2.2.2.2.1
  have h6 := tightTail hb.2.1 (Or.inr ⟨rfl,rfl⟩) hb.2.2.2.2.2
  have h7 := divCancel 16 ((22:R)^4) (by grind)
  have h8 := hb.2.2.2.1
  have h9 : B.z12*alpha B = B.z6 := divCancel _ _ h8
  constructor
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 100000*alpha B ≤ 106091)
      (Preorder.le_of_lt h8)
    grind
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1061 ≤ 1000*alpha B)
      (Preorder.le_of_lt h8)
    grind

end
end PlanarLJ.Analysis
