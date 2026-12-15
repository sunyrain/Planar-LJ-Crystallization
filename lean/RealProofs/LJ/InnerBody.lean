import LJ.Label

/-! Uniform interior test squares at every point of a scaled and rotated
Wulff body, including vertices. All lengths are macroscopic. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def segment (q : R) (y z : P R) : P R :=
  ((1-q)*y.1+q*z.1,(1-q)*y.2+q*z.2)

def RoundCore (K : P R → Prop) : Prop :=
  ∃ B L : R, 0 < B ∧ 0 < L ∧ (∀ y, K y → norm2 y ≤ L) ∧
    ∀ y, K y → ∀ z, norm2 z ≤ B → ∀ q, 0 ≤ q → q ≤ 1 → K (segment q y z)

def testSquare (v : P R) (s : R) (x : P R) : Prop :=
  (v.1-s ≤ x.1 ∧ x.1 ≤ v.1+s) ∧ (v.2-s ≤ x.2 ∧ x.2 ≤ v.2+s)

theorem convexWulff {c : P R → R} {x y : P R} (hx : wulff c x) (hy : wulff c y)
    {q : R} (h0 : 0 ≤ q) (h1 : q ≤ 1) : wulff c (segment q x y) := by
  intro ν h
  have hu := OrderedRing.mul_le_mul_of_nonneg_left (hx ν h) (by grind : 0 ≤ 1-q)
  have hv := OrderedRing.mul_le_mul_of_nonneg_left (hy ν h) h0
  unfold dot segment at *
  simp only
  grind

def undo (t : R) (u z : P R) : P R := scale (1/t) (rot (u.1,-u.2) z)

theorem inverseSim {t : R} {u : P R} (ht : 0 < t) (hu : unit u) (z : P R) :
    scale t (rot u (undo t u z)) = z ∧ t^2*norm2 (undo t u z) = norm2 z := by
  have he := divCancel 1 _ ht
  have h : u.1*u.1+u.2*u.2 = 1 := hu
  have hi : rot u (rot (u.1,-u.2) z) = z := by
    have h1 := congrArg (fun a => a*z.1) h
    have h2 := congrArg (fun a => a*z.2) h
    unfold rot
    apply Prod.ext <;> simp only <;> grind
  have hh (v : P R) : scale t (rot u (scale (1/t) v)) = rot u v := by
    have h1 := congrArg (fun a => a*(rot u v).1) he
    have h2 := congrArg (fun a => a*(rot u v).2) he
    unfold scale rot at *
    apply Prod.ext <;> simp only at * <;> grind
  have h0 : scale t (rot u (undo t u z)) = z := (hh _).trans hi
  have h3 := congrArg norm2 h0
  rw [normScale,normRot,show norm2 u = 1 from hu] at h3
  exact ⟨h0,by grind⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem mapSegment (t q : R) (u x y : P R) :
    scale t (rot u (segment q x y)) = segment q (scale t (rot u x)) (scale t (rot u y)) := by
  unfold scale rot segment
  apply Prod.ext <;> simp only <;> grind

theorem coreBody {B : Bulk R} {root : R → R} {S : Surface R} {u : P R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hi : InteriorBound S.c) (hu : unit u) : RoundCore (crystal B root S.c S.A u) := by
  let t := root (B.b/S.A)
  have hd := hs.2.1
  have hdiv : 0 < B.b/S.A := by
    have h := divCancel B.b _ hd
    have := hb.1
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : B.b/S.A ≤ 0) (Preorder.le_of_lt hd)
    grind
  have ht : 0 < t := rootPos hr hdiv
  have h2 : 0 < t^2 := by have := OrderedRing.mul_pos ht ht; grind
  obtain ⟨r,hr',hc⟩ := hi
  obtain ⟨L,hL⟩ := hs.2.2.1
  have hp := Compact.absBounds L
  refine ⟨t^2*(r*r),t^2*(modR L+1),OrderedRing.mul_pos h2 (OrderedRing.mul_pos hr' hr'),
    OrderedRing.mul_pos h2 (by grind),?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    change norm2 (scale t (rot u w)) ≤ _
    rw [normScale,normRot,show norm2 u = 1 from hu]
    have := hL _ hw
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) (Preorder.le_of_lt h2)
  · rintro _ ⟨w,hw,rfl⟩ z hz q hq hq'
    obtain ⟨he,he'⟩ := inverseSim ht hu z
    have hh : norm2 (undo t u z) ≤ r*r := posCancel h2 (by rw [he']; exact hz)
    have hsq (p : P R) (hh' : norm2 p ≤ r*r) : wulff S.c p := by
      have := OrderedRing.sq_nonneg (a := p.1)
      have := OrderedRing.sq_nonneg (a := p.2)
      change p.1*p.1+p.2*p.2 ≤ r*r at hh'
      exact innerBox hr' hc (coordBound (a := p.1) (Preorder.le_of_lt hr') (by grind))
        (coordBound (a := p.2) (Preorder.le_of_lt hr') (by grind))
    refine ⟨segment q w (undo t u z),convexWulff hw (hsq _ hh) hq hq',?_⟩
    change segment q (scale t (rot u w)) z = scale t (rot u (segment q w (undo t u z)))
    rw [mapSegment,he]

theorem distTwo (x y z : P R) : d2 x z ≤ 2*d2 x y+2*d2 y z := by
  have := OrderedRing.sq_nonneg (a := x.1-2*y.1+z.1)
  have := OrderedRing.sq_nonneg (a := x.2-2*y.2+z.2)
  unfold d2 norm2 dot csub
  simp only
  grind

theorem smallFraction {d b : R} (hd : 0 < d) (hb : 0 < b) :
    ∃ q : R, 0 < q ∧ q ≤ 1 ∧ 8*(q*q)*b ≤ d*d := by
  let q := d*d/(d*d+8*b)
  have hp := OrderedRing.mul_pos hd hd
  have ht : 0 < d*d+8*b := by grind
  have he : (d*d+8*b)*q = d*d := divCancel _ _ ht
  have h0 : 0 < q := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : q ≤ 0) (Preorder.le_of_lt ht)
    grind
  have h1 : q ≤ 1 := by apply posCancel ht; grind
  have h2 := OrderedRing.mul_pos hp h0
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right h1
    (Preorder.le_of_lt (OrderedRing.mul_pos h0 hb))
  exact ⟨q,h0,h1,by grind⟩

theorem squareD2 {v x : P R} {s : R} (h : testSquare v s x) : d2 x v ≤ 2*s*s := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  have hh := OrderedRing.mul_nonneg (by grind : 0 ≤ s+x.1-v.1) (by grind : 0 ≤ s-x.1+v.1)
  have hv := OrderedRing.mul_nonneg (by grind : 0 ≤ s+x.2-v.2) (by grind : 0 ≤ s-x.2+v.2)
  unfold d2 norm2 dot csub
  simp only
  grind

theorem fromScaledDistance {q : R} (hq : 0 < q) (x y : P R) :
    ∃ z, x = segment q y z ∧ q*q*norm2 z = d2 x (scale (1-q) y) := by
  let v := scale (1-q) y
  let z := ((x.1-v.1)/q, (x.2-v.2)/q)
  have h1 : q*z.1 = x.1-v.1 := divCancel _ _ hq
  have h2 : q*z.2 = x.2-v.2 := divCancel _ _ hq
  refine ⟨z,?_,?_⟩
  · change q*z.1 = x.1-(1-q)*y.1 at h1
    change q*z.2 = x.2-(1-q)*y.2 at h2
    unfold segment
    apply Prod.ext <;> simp only <;> grind
  · change q*q*(z.1*z.1+z.2*z.2) = (x.1-v.1)*(x.1-v.1)+(x.2-v.2)*(x.2-v.2)
    rw [← h1,← h2]
    grind

theorem uniformSquares {root : R → R} (hr : RealField R root) {K : P R → Prop}
    (hc : RoundCore K) {d : R} (hd : 0 < d) :
    ∃ s : R, 0 < s ∧ ∀ y, K y → ∃ v, ∀ x, testSquare v s x → K x ∧ 4*d2 x y ≤ d*d := by
  obtain ⟨B,L,hb,hl,hL,hK⟩ := hc
  obtain ⟨q,hq,h1,h2⟩ := smallFraction hd (by grind : 0 < B+L)
  have hq' := OrderedRing.mul_pos hq hq
  have ht := Compact.halfPos (OrderedRing.mul_pos hq' hb)
  let s := root (q*q*B/2)
  have hs : 0 < s := rootPos hr ht
  have he : 2*(s*s) = q*q*B := by
    have h : s*s = q*q*B/2 := (hr.2.2.1 _ (Preorder.le_of_lt ht)).2
    rw [h]
    exact divCancel _ _ (by grind)
  refine ⟨s,hs,?_⟩
  intro y hy
  let v := scale (1-q) y
  refine ⟨v,?_⟩
  intro x hx
  have h3 := squareD2 hx
  have h4 : d2 v y = q*q*norm2 y := by
    unfold v scale d2 norm2 dot csub
    simp only
    grind
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left (hL _ hy) (Preorder.le_of_lt hq')
  have h6 := distTwo x v y
  refine ⟨?_,by grind⟩
  obtain ⟨z,hz,hz'⟩ := fromScaledDistance hq x y
  change q*q*norm2 z = d2 x v at hz'
  rw [hz]
  exact hK y hy z (posCancel hq' (by grind)) q (Preorder.le_of_lt hq) h1

theorem shiftedAvg {root : R → R} (hr : RealField R root) {s : R} (hs : 0 < s) (a : R) :
    Eventually (fun k => s ≤ avg k (fun x => ind (a-s ≤ x ∧ x ≤ a+s))) := by
  obtain ⟨N,hN,hN'⟩ := largeNat hr hs 1
  obtain ⟨M,hM⟩ := hr.2.1 (modR a+s)
  refine ⟨max N M,?_⟩
  intro k hk
  have hl := le_trans (Preorder.le_of_lt hM) (natOrder (by omega : M ≤ k))
  have ha := Compact.absBounds a
  have h := intervalAvg (by grind : a-s ≤ a+s) (by omega : 0 < k)
    (by grind) (by grind) (Preorder.le_of_lt (hN' k (by omega)))
  dsimp only at h
  grind

theorem squareCost {root : R → R} (hr : RealField R root) {s : R} (hs : 0 < s)
    {v : P R} {f : P R → R} {e : R} (hl : limit (quad f) e) (hn : ∀ x, 0 ≤ f x)
    (hf : ∀ x, testSquare v s x → 1 ≤ f x) : s*s ≤ e := by
  apply eventualLower hl
  obtain ⟨N,hN⟩ := shiftedAvg hr hs v.1
  obtain ⟨M,hM⟩ := shiftedAvg hr hs v.2
  refine ⟨N+M+1,?_⟩
  intro k hk
  have hk0 : 0 < k := by omega
  let a := fun x => (ind (v.1-s ≤ x ∧ x ≤ v.1+s):R)
  let b := fun x => (ind (v.2-s ≤ x ∧ x ≤ v.2+s):R)
  have h1 : s ≤ avg k a := hN k (by omega)
  have h2 : s ≤ avg k b := hM k (by omega)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt hs)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h2 (by grind : 0 ≤ avg k a)
  rw [quadEq _ _ hk0]
  apply le_trans (b := avg k (fun x => avg k (fun y => a x * b y)))
  · simp only [avgMul,avgRight]
    grind
  apply avgMono hk0
  intro x _
  apply avgMono hk0
  intro y _
  have h5 := hn (x,y)
  have h6 := hf (x,y)
  unfold testSquare at h6
  simp only at h6
  unfold a b ind
  split <;> split <;> grind

end
end PlanarLJ.Analysis
