import LJ.FiniteBulk

/-! A uniform, algebraic remainder estimate for moving an endpoint
of a closest pair. All estimates are in the original LJ units. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem shiftParameters {t w e : R} (ht : 0 < t) (ht' : 12*t ≤ 1)
    (hw : -1 ≤ w ∧ w ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) :
    let h := 2*t*w+t*t*e;
    -3*t ≤ h ∧ h ≤ 3*t ∧ 3 ≤ 4*(1+h) ∧ h*h ≤ 9*t*t := by
  have hp := Preorder.le_of_lt ht
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hw.1 hp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hw.2 hp
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left he.2 (OrderedRing.mul_nonneg hp hp)
  have h4 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hp hp) he.1
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left ht' hp
  let h := 2*t*w+t*t*e
  have h6 : -3*t ≤ h ∧ h ≤ 3*t := by unfold h; grind
  have h7 := OrderedRing.mul_nonneg (by grind : 0 ≤ 3*t-h) (by grind : 0 ≤ 3*t+h)
  exact ⟨h6.1,h6.2,by grind,by grind⟩

theorem reciprocalRemainder {t w e h b : R} (ht : 0 < t) (ht' : 12*t ≤ 1)
    (hw : -1 ≤ w ∧ w ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (hh : h = 2*t*w+t*t*e) (hb : (1+h)^3*b = 1) :
    -3*t*t ≤ b-1+6*t*w ∧ b-1+6*t*w ≤ 864*t*t ∧ (b-1)^2 ≤ 22500*t*t := by
  have h0 : -3*t ≤ h ∧ h ≤ 3*t ∧ 3 ≤ 4*(1+h) ∧ h*h ≤ 9*t*t := by
    rw [hh]
    exact shiftParameters ht ht' hw he
  have hp := Preorder.le_of_lt ht
  have ht2 := OrderedRing.mul_nonneg hp hp
  have ht3 := OrderedRing.mul_le_mul_of_nonneg_left ht' hp
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hw.1 hp
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hw.2 hp
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left he.2 ht2
  have h4 := OrderedRing.mul_nonneg ht2 he.1
  have h5 := cubeMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ 2*(1+h))
  have h6 := OrderedRing.sq_nonneg (a := h)
  have h7 : 0 ≤ 6+8*h+3*h*h ∧ 6+8*h+3*h*h ≤ 12 := by grind
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left h7.2 (by grind : 0 ≤ h*h)
  have h9 := OrderedRing.mul_nonneg (by grind : 0 ≤ h*h) h7.1
  have h10 := OrderedRing.mul_le_mul_of_nonneg_right h5 ht2
  have h11 : (1+h)^3*(b-1+3*h) = h*h*(6+8*h+3*h*h) := by grind
  have hx : 0 < (1+h)^3 := by grind
  have ha : 0 ≤ b-1+3*h := by apply posCancel hx; grind
  have hc : b-1+3*h ≤ 864*t*t := by apply posCancel hx; grind
  have hd := OrderedRing.mul_nonneg (by grind : 0 ≤ 150*t-(b-1))
    (by grind : 0 ≤ 150*t+(b-1))
  grind

theorem pairRemainder {t w e h b a : R} (ht : 0 < t) (ht' : 12*t ≤ 1)
    (hw : -1 ≤ w ∧ w ≤ 1) (he : 0 ≤ e ∧ e ≤ 1)
    (hh : h = 2*t*w+t*t*e) (hb : (1+h)^3*b = 1)
    (ha : 0 ≤ a ∧ a ≤ 11) :
    (a*b)^2 - 2*(a*b) - (a^2-2*a) ≤ t*(12*a*(1-a)*w) + 300000*t*t*a := by
  obtain ⟨h1,h2,h3⟩ := reciprocalRemainder ht ht' hw he hh hb
  have ht2 := OrderedRing.mul_pos ht ht
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h2 ha.1
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left h3 ha.1
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right ha.2 (Preorder.le_of_lt ht2)
  have h7 : 2*(a-1)*(b-1+6*t*w) + a*(b-1)^2 ≤ 300000*t*t := by grind
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left h7 ha.1
  grind

theorem ratioGeometry {x y z : P R} (hn : x ≠ z) (hd : d2 x y ≤ d2 x z) :
    (-1 ≤ angularRatio x y z ∧ angularRatio x y z ≤ 1) ∧
    (0 ≤ d2 x y / d2 x z ∧ d2 x y / d2 x z ≤ 1) := by
  have hp := squarePos x z hn
  have h1 : 0 ≤ d2 x y + d2 x z - 2*dot (csub z x) (csub y x) := by
    have := OrderedRing.sq_nonneg (a := z.1-y.1)
    have := OrderedRing.sq_nonneg (a := z.2-y.2)
    unfold d2 norm2 dot csub
    simp only
    grind
  have h2 : 0 ≤ d2 x y := by
    have := OrderedRing.sq_nonneg (a := x.1-y.1)
    have := OrderedRing.sq_nonneg (a := x.2-y.2)
    unfold d2 norm2 dot csub
    simp only
    grind
  refine ⟨⟨angularLower hn hd,?_⟩,?_,?_⟩
  · unfold angularRatio
    apply posCancel hp
    rw [divCancel _ _ hp]
    grind
  · apply posCancel hp
    rw [divCancel _ _ hp]
    grind
  · apply posCancel hp
    rw [divCancel _ _ hp]
    grind

theorem shiftDistance {x y z : P R} (hn : x ≠ z) (t : R) :
    d2 (moved x (csub y x) t) z =
      d2 x z*(1+(2*t*angularRatio x y z + t*t*(d2 x y/d2 x z))) := by
  have hp := squarePos x z hn
  have h1 := congrArg (fun a => 2*t*a) (divCancel (dot (csub z x) (csub y x)) _ hp)
  have h2 := congrArg (fun a => t*t*a) (divCancel (d2 x y) _ hp)
  have h3 : norm2 (csub y x) = d2 x y := distSymm y x
  rw [distMove,incD,h3]
  unfold angularRatio
  grind

theorem relWeight (B : Bulk R) {x z p : P R} {q : R} (hn : x ≠ z)
    (hn' : p ≠ z) (hq : 0 < q) (hd : d2 p z = d2 x z*q) :
    coeff B p z = coeff B x z * (1/q^3) := by
  have h1 := coeffPoly B x z hn
  have h2 := coeffPoly B p z hn'
  have h3 := divCancel 1 _ (cubePos hq)
  have h4 := congrArg (fun a => (d2 x z)^3*coeff B x z*a) h3
  apply cancelEq (cubePos (squarePos p z hn'))
  rw [hd] at *
  grind

theorem smallMovePair {B : Bulk R} (hb : B.correct) {x y z : P R} (hy : x ≠ y)
    (hz : x ≠ z) (hd : d2 x y ≤ d2 x z) (hs : 4 < 9*d2 x y)
    (ha : coeff B x y < 11) {t : R} (ht : 0 < t) (ht' : 12*t ≤ 1) :
    let p := moved x (csub y x) t
    1 ≤ 4*d2 p z ∧
      pair B p z - pair B x z ≤ t*forceTerm B x (csub y x) z + 300000*t*t*coeff B x z := by
  let p := moved x (csub y x) t
  let h := 2*t*angularRatio x y z + t*t*(d2 x y/d2 x z)
  have hp : d2 p z = d2 x z*(1+h) := shiftDistance hz t
  obtain ⟨hw,he⟩ := ratioGeometry hz hd
  have hq : 3 ≤ 4*(1+h) := (shiftParameters ht ht' hw he).2.2.1
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hq (Preorder.le_of_lt (squarePos x z hz))
  have h2 : 1 ≤ 4*d2 p z := by grind
  have hne : p ≠ z := by
    intro hh
    rw [hh] at h2
    unfold d2 norm2 dot csub at h2
    simp only at h2
    grind
  have h3 := relWeight B hz hne (by grind : 0 < 1+h) hp
  have h4 := cubeMono (Preorder.le_of_lt (squarePos x y hy)) hd
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right h4 (coeffPos hb x z)
  have h6 := coeffPoly B x z hz
  have h7 := coeffPoly B x y hy
  have h8 : coeff B x z ≤ coeff B x y := by apply posCancel (cubePos (squarePos _ _ hy)); grind
  have h9 := divCancel 1 _ (cubePos (by grind : 0 < 1+h))
  have h10 := pairRemainder ht ht' hw he (show h = _ from rfl) h9
    ⟨coeffPos hb x z, by grind⟩
  refine ⟨h2,?_⟩
  change pair B p z - pair B x z ≤ _
  rw [pairCoeff,pairCoeff,h3]
  exact h10

theorem coeffTotal {B : Bulk R} (hb : B.correct) {s : R} (hs : 0 < s) {Y : Config R}
    (hY : Sep s Y) {x y : P R} (hne : x ≠ y) (he : d2 x y = s*s)
    (ha : coeff B x y < 11) (hd : ∀ z ∈ Y, d2 x y ≤ d2 x z) :
    vsum Y (coeff B x) ≤ 423 := by
  have hone : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  have h1 := tailEstimate B hb x hs 1 (by decide) Y hY (by
    intro z hz
    have := hd z hz
    rw [hone]
    grind)
  rw [hone] at h1
  have h2 := coeffPoly B x y hne
  rw [he] at h2
  have h3 := cubePos hs
  have h4 : 0 < s^6 := by have := OrderedRing.mul_pos h3 h3; grind
  have h5 := OrderedRing.mul_lt_mul_of_pos_left ha h4
  apply posCancel h4
  grind

theorem rowRemainder {B : Bulk R} (hb : B.correct) {s : R} (hs : 0 < s)
    {x y : P R} {Y : Config R} (hY : Sep s (x::Y)) (hne : x ≠ y)
    (he : d2 x y = s*s) (hs' : 4 < 9*d2 x y) (ha : coeff B x y < 11)
    {t : R} (ht : 0 < t) (ht' : 12*t ≤ 1) :
    let p := moved x (csub y x) t
    (∀ z ∈ Y, 1 ≤ 4*d2 p z) ∧
      energy B (p::Y) - energy B (x::Y) ≤ t*vsum Y (forceTerm B x (csub y x)) + 126900000*t*t := by
  let p := moved x (csub y x) t
  have hn : ∀ z ∈ Y, x ≠ z := fun _ h h' => (List.nodup_cons.mp hY.1).1 (h' ▸ h)
  have hd : ∀ z ∈ Y, d2 x y ≤ d2 x z := by
    intro z hz
    rw [he]
    exact hY.2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ hz) (hn z hz)
  have hall := fun z hz => smallMovePair hb hne (hn z hz) (hd z hz) hs' ha ht ht'
  have h1 : vsum Y (fun z => pair B p z - pair B x z) ≤
      vsum Y (fun z => t*forceTerm B x (csub y x) z + 300000*t*t*coeff B x z) :=
    sumCompare _ _ _ (fun z hz => (hall z hz).2)
  rw [sumSub,sum_add,sum_mul,sum_mul] at h1
  have h2 := (sepPart (Y := [x]) (Z := Y) hY (List.Perm.refl _)).2.1
  have h3 := coeffTotal hb hs h2 hne he ha hd
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (Preorder.le_of_lt (OrderedRing.mul_pos ht ht))
  refine ⟨fun z hz => (hall z hz).1,?_⟩
  change energy B (p::Y) - energy B (x::Y) ≤ _
  rw [addOne,addOne]
  grind

end
end PlanarLJ.Analysis
