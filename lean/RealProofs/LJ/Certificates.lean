import LJ.Contact

/-! Finite integer bounds for two infinite series. The constants are
verified in the kernel from 45 by 45 coefficient coordinates. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def axisZ : Nat → List Int
  | 0 => [0]
  | k+1 => ((k+1:Nat):Int) :: (-(((k+1:Nat):Int))) :: axisZ k

def form (i j : Int) : Nat := (i*i+i*j+j*j).toNat

def low (q T n : Nat) := if n = 0 then 0 else T/n^q
def high (q T n : Nat) := if n = 0 then 0 else T/n^q+1

def tot (k : Nat) (f : Nat → Nat) :=
  ((axisZ k).map fun i => ((axisZ k).map fun j => f (form i j)).sum).sum

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verifySeries :
    6375873380172 ≤ tot 22 (low 3 (10^12)) ∧
    tot 22 (high 6 (10^12)) ≤ 6009813929756 ∧
    106091*6009813929756 ≤ 100000*6375873380172 ∧
    63757*10^12 ≤ 10000*6375873380172 := by decide +kernel

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem axisMap (k : Nat) : (axisZ k).map (intR (R := R)) = axis k := by
  have h0 : (natR 0:R) = 0 := rfl
  induction k with
  | zero =>
    have hh : (intR 0:R) = 0 := by change (0:R)-0 = 0; grind
    simp [axisZ,axis,hh]
  | succ k ih =>
    have ha : (intR (((k+1:Nat):Int)):R) = natR (k+1) := by
      rw [intVia (z := ((k+1:Nat):Int)) (k+1) 0 (by omega),h0]
      grind
    have hb : (intR (-((k+1:Nat):Int)):R) = -natR (k+1) := by
      rw [intVia (z := -((k+1:Nat):Int)) 0 (k+1) (by omega),h0]
      grind
    rw [axisZ,List.map_cons,List.map_cons,ha,hb,ih,axis]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem natPower (n q : Nat) : (natR (n^q):R) = (natR n)^q := by
  induction q with
  | zero =>
    rw [Nat.pow_zero]
    change (0:R)+1 = (natR n)^0
    grind
  | succ q ih => rw [Nat.pow_succ,natMul,ih,Semiring.pow_succ]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mapNatSum {I : Type} (l : List I) (f : I → Nat) :
    (natR (l.map f).sum:R) = vsum l (fun x => natR (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,natAdd,ih]
    rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem totEq (k : Nat) (f : Nat → Nat) :
    (natR (tot k f):R) = vsum (axisZ k) (fun i =>
      vsum (axisZ k) (fun j => natR (f (form i j)))) := by
  simp only [tot,mapNatSum]

theorem formMetric {b : R} (hb : 4*b*b = 3) (i j : Int) :
    norm2 (latticePoint b (intR i) (intR j)) = natR (form i j) := by
  have h : 0 ≤ i*i+i*j+j*j := by
    have h1 : 0 ≤ i^2 := OrderedRing.sq_nonneg
    have h2 : 0 ≤ j^2 := OrderedRing.sq_nonneg
    have h3 : 0 ≤ (i+j)^2 := OrderedRing.sq_nonneg
    have h4 : (i+j)^2+i^2+j^2 = 2*(i*i+i*j+j*j) := by grind
    omega
  have he : (intR (i*i+i*j+j*j):R) = natR (form i j) := by
    have h0 : (natR 0:R) = 0 := rfl
    rw [intVia (form i j) 0 (by unfold form; omega),h0]
    grind
  rw [triMetric hb,← he]
  simp only [intAdd,intMul]

theorem boundOne (p : P R) (q T n : Nat) (h : norm2 p = natR n) :
    natR (low q T n) ≤ natR T * zterm q p ∧ natR T * zterm q p ≤ natR (high q T n) := by
  by_cases hz : n = 0
  · subst n
    have he : p = origin := by
      apply Classical.byContradiction
      intro hn
      have hh := squarePos p origin hn
      rw [distZero,h] at hh
      change (0:R) < 0 at hh
      grind
    rw [low,high,if_pos rfl,if_pos rfl,he,zterm,if_pos rfl]
    rw [show (natR 0:R) = 0 from rfl]
    grind
  have hn := natPos (R := R) (by omega : 0 < n)
  have hp : p ≠ origin := by
    intro he
    rw [he] at h
    change 0*0+0*0 = natR n at h
    grind
  have hq := Nat.pow_pos (n := q) (by omega : 0 < n)
  have h1 := natOrder (R := R) (Nat.mul_div_le T (n^q))
  have h2 := natOrder (R := R) (Nat.le_of_lt (Nat.lt_mul_div_succ T hq))
  have h3 := natPos (R := R) hq
  rw [natMul,natPower] at h1 h2
  rw [natPower] at h3
  rw [low,high,if_neg hz,if_neg hz,zterm,if_neg hp,h,divProd]
  constructor <;> apply posCancel h3 <;> rw [divCancel _ _ h3] <;> assumption

theorem sumBracket {I : Type} (l : List I) (f g h : I → R)
    (p : ∀ i, f i ≤ g i ∧ g i ≤ h i) :
    vsum l f ≤ vsum l g ∧ vsum l g ≤ vsum l h :=
  ⟨sumCompare _ _ _ (fun i _ => (p i).1),sumCompare _ _ _ (fun i _ => (p i).2)⟩

theorem encloseBox {b : R} (hb : 4*b*b = 3) (k q T : Nat) :
    natR (tot k (low q T)) ≤ natR T * Zsum b q k ∧
    natR T * Zsum b q k ≤ natR (tot k (high q T)) := by
  have hh : natR T*Zsum b q k = vsum (axisZ k) (fun i => vsum (axisZ k) (fun j =>
      natR T * zterm q (latticePoint b (intR i) (intR j)))) := by
    rw [← rectEq,rect,← axisMap]
    simp only [sumMap,sum_mul,power]
  rw [hh,totEq,totEq]
  apply sumBracket
  intro i
  apply sumBracket
  intro j
  exact boundOne _ _ _ _ (formMetric hb i j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nrTen : (natR 10:R) = 10 := by
  change (0:R)+1+1+1+1+1+1+1+1+1+1 = 10
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr106091 : (natR 106091:R) = 106091 := by
  have h10 : (natR 10:R) = 10 := by
    rw [show 10 = 1*10+0 by decide,natAdd,natMul,(by change (0:R)+1 = 1; grind : (natR 1:R) = 1),nrTen,(by change (0:R) = 0; grind : (natR 0:R) = 0)]
    grind
  have h106 : (natR 106:R) = 106 := by
    rw [show 106 = 10*10+6 by decide,natAdd,natMul,h10,(by change (0:R)+1+1+1+1+1+1 = 6; grind : (natR 6:R) = 6)]
    grind
  have h1060 : (natR 1060:R) = 1060 := by
    rw [show 1060 = 106*10+0 by decide,natAdd,natMul,h106,nrTen,(by change (0:R) = 0; grind : (natR 0:R) = 0)]
    grind
  have h10609 : (natR 10609:R) = 10609 := by
    rw [show 10609 = 1060*10+9 by decide,natAdd,natMul,h1060,nrTen,(by change (0:R)+1+1+1+1+1+1+1+1+1 = 9; grind : (natR 9:R) = 9)]
    grind
  have h106091 : (natR 106091:R) = 106091 := by
    rw [show 106091 = 10609*10+1 by decide,natAdd,natMul,h10609,nrTen,(by change (0:R)+1 = 1; grind : (natR 1:R) = 1)]
    grind
  exact h106091

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr63757 : (natR 63757:R) = 63757 := by
  have h63 : (natR 63:R) = 63 := by
    rw [show 63 = 6*10+3 by decide,natAdd,natMul,(by change (0:R)+1+1+1+1+1+1 = 6; grind : (natR 6:R) = 6),nrTen,(by change (0:R)+1+1+1 = 3; grind : (natR 3:R) = 3)]
    grind
  have h637 : (natR 637:R) = 637 := by
    rw [show 637 = 63*10+7 by decide,natAdd,natMul,h63,nrTen,(by change (0:R)+1+1+1+1+1+1+1 = 7; grind : (natR 7:R) = 7)]
    grind
  have h6375 : (natR 6375:R) = 6375 := by
    rw [show 6375 = 637*10+5 by decide,natAdd,natMul,h637,nrTen,(by change (0:R)+1+1+1+1+1 = 5; grind : (natR 5:R) = 5)]
    grind
  have h63757 : (natR 63757:R) = 63757 := by
    rw [show 63757 = 6375*10+7 by decide,natAdd,natMul,h6375,nrTen,(by change (0:R)+1+1+1+1+1+1+1 = 7; grind : (natR 7:R) = 7)]
    grind
  exact h63757

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr100000 : (natR 100000:R) = 100000 := by
  rw [show 100000 = 10^5 by decide,natPower,nrTen]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr10000 : (natR 10000:R) = 10000 := by
  rw [show 10000 = 10^4 by decide,natPower,nrTen]
  grind

theorem ratioTransfer {b : R} {L U T : Nat} (ht : 0 < T) (hb : 4*b*b = 3)
    (hl : L ≤ tot 22 (low 3 T)) (hu : tot 22 (high 6 T) ≤ U) (hv : 106091*U ≤ 100000*L) :
    106091 * Zsum b 6 22 ≤ 100000 * Zsum b 3 22 := by
  have h1 := le_trans (natOrder hl) (encloseBox hb 22 3 T).1
  have h2 := le_trans (encloseBox hb 22 6 T).2 (natOrder hu)
  have h3 := natOrder (R := R) hv
  rw [natMul,natMul,nr106091,nr100000] at h3
  apply posCancel (natPos ht)
  grind

theorem ratioBox22 {b : R} (hb : 4*b*b = 3) : 106091 * Zsum b 6 22 ≤ 100000 * Zsum b 3 22 :=
  ratioTransfer (by decide : 0 < 10^12) hb verifySeries.1 verifySeries.2.1 verifySeries.2.2.1

theorem z6Transfer {B : Bulk R} (hb : B.correct) {L T : Nat} (ht : 0 < T)
    (hl : L ≤ tot 22 (low 3 T)) (hv : 63757*T ≤ 10000*L) : 63757 ≤ 10000*B.z6 := by
  have h1 := le_trans (natOrder hl) (encloseBox hb.2.1 22 3 T).1
  have h2 := natOrder (R := R) hv
  rw [natMul,natMul,nr63757,nr10000] at h2
  have h3 := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 22).1
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (Preorder.le_of_lt (natPos ht))
  apply posCancel (natPos ht)
  grind

theorem z6Floor {B : Bulk R} (hb : B.correct) : 63757 ≤ 10000*B.z6 :=
  z6Transfer hb (by decide : 0 < 10^12) verifySeries.1 verifySeries.2.2.2

theorem floorTail {b : R} (hb : 4*b*b = 3) {k : Nat} (hk : 2 ≤ k) (x : P R)
    (hx : x ∈ shell b k) : 106091*zterm 6 x ≤ 100000*zterm 3 x := by
  have h1 := shellLower hb k x hx
  have h2 := natOrder (R := R) (by omega : 3 ≤ k+1)
  rw [nr3] at h2
  have h3 := squareMono (by grind : (0:R) ≤ 3) h2
  have h4 := cubeMono (by grind : (0:R) ≤ 2) (by grind : 2 ≤ norm2 x)
  have h5 := cubePos (by grind : 0 < norm2 x)
  have h6 := OrderedRing.mul_pos h5 h5
  have h7 : 0 < (norm2 x)^6 := by grind
  have he : x ≠ origin := by
    intro hh
    rw [hh] at h1
    change _ ≤ 2 * (0*0+0*0:R) at h1
    grind
  rw [zterm,if_neg he,zterm,if_neg he]
  have := divCancel 1 _ h7
  have := congrArg (fun t => (norm2 x)^3*t) (divCancel 1 _ h5)
  apply posCancel h7
  grind

theorem floorBoxes {b : R} (hb : 4*b*b = 3) {k : Nat} (hk : 22 ≤ k) :
    106091*Zsum b 6 k ≤ 100000*Zsum b 3 k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 22 ≤ k
    · have h1 := ih h
      have h2 := sumCompare (shell b k) _ _ (floorTail hb (by omega : 2 ≤ k))
      rw [sum_mul,sum_mul] at h2
      unfold Zsum at *
      rw [latticeBox,appendSum,appendSum]
      grind
    · have he : k = 21 := by omega
      subst k
      exact ratioBox22 hb

theorem alphaSharp {B : Bulk R} (hb : B.correct) : 106091 ≤ 100000 * alpha B := by
  have h : 106091*B.z12 ≤ 100000*B.z6 := by
    apply Classical.byContradiction
    intro hn
    let d := (106091*B.z12-100000*B.z6)/106091
    have hd : 106091*d = 106091*B.z12-100000*B.z6 := divCancel _ _ (by grind)
    have hp : 0 < d := by grind
    obtain ⟨k,hk⟩ := hb.2.2.2.2.2 d hp
    have h1 := close_lower (hk (k+22) (by omega))
    have h2 := floorBoxes hb.2.1 (by omega : 22 ≤ k+22)
    have h3 := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 (k+22)).1
    grind
  have he : B.z12 * alpha B = B.z6 := divCancel _ _ hb.2.2.2.1
  apply posCancel hb.2.2.2.1
  grind

theorem energyCeiling {B : Bulk R} (hb : B.correct) : 1000*eStar B < -3382 := by
  have ha := alphaSharp hb
  have hz := z6Floor hb
  have he := bulkValue B hb
  have h1 : B.z12 * alpha B = B.z6 := divCancel _ _ hb.2.2.2.1
  have h2 := congrArg (fun t => t * alpha B) h1
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right ha (Preorder.le_of_lt hb.2.2.1)
  grind

end
end PlanarLJ.Analysis
