import LJ.Virial
import LJ.DilationDigits
/-! Dilation limit from Appendix F.7. The general limit uses the actual
thermodynamic energy. Identification with eStar is a separate equivalence. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PlanarLJ.Compact

theorem nearLimitEquiv {u : Nat → R} {a : R} :
    Near natTail u a ↔ limit u a := by
  constructor
  · intro h d hd
    apply natTail.mono (h d hd)
    intro i hi
    unfold close modR
    split <;> grind
  · intro h d hd
    apply natTail.mono (p := fun n => close (u n) a d) (h d hd)
    intro i hi
    have := close_lower hi
    have := close_upper hi
    grind

theorem nearPowers {u : Nat → R} {a : R} (h : Near natTail u a) (q : Nat) :
    Near natTail (fun n => (u n)^q) (a^q) := by
  induction q with
  | zero =>
    simp only [Semiring.pow_zero]
    exact fixed
  | succ q ih =>
    simp only [Semiring.pow_succ]
    exact Compact.mul ih h

theorem nearStretch {root : R → R} (hr : RealField R root) {c : R} (hc : 0 < c) :
    Near natTail (stretch root c) 1 := by
  intro d hd
  obtain ⟨N,hN⟩ := rootLarge hr (c/d)
  refine ⟨N+1,?_⟩
  intro n hn
  have h1 := hN n (by omega)
  have h2 := OrderedRing.mul_lt_mul_of_pos_left h1 hd
  have h3 := divCancel c _ hd
  have hp := rootPos hr (natPos (by omega : 0 < n))
  have h4 := divCancel c _ hp
  have h5 : c/root (natR n) < d := by
    apply Classical.byContradiction
    intro hn'
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : d ≤ c/root (natR n)) (Preorder.le_of_lt hp)
    grind
  have h6 := positiveRatio hc hp
  unfold stretch
  grind

theorem nearSecant {root : R → R} (hr : RealField R root) {c : R} (hc : 0 < c) :
    Near natTail (fun n => secant6 (stretch root c n)) 6 := by
  have h := nearStretch hr hc
  have t1 := Compact.add (fixed (a := (1:R))) h
  have t2 := Compact.add t1 (nearPowers h 2)
  have t3 := Compact.add t2 (nearPowers h 3)
  have t4 := Compact.add t3 (nearPowers h 4)
  have t5 := Compact.add t4 (nearPowers h 5)
  have t6 := nearRecip (nearPowers h 6) (by grind)
  have ht := Compact.mul t5 t6
  rw [show (1+1+(1:R)^2+1^3+1^4+1^5)*(1/1^6) = 6 by grind] at ht
  exact ht

def dilationGap (B : Bulk R) (root : R → R) (c : R) (F : Nat → R)
    (X : Nat → Config R) (n : Nat) :=
  energy B (scaledSites (stretch root c n) (X n)) - F n

theorem dilationLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {X : Nat → Config R} (hx : GroundSequence B F X)
    {c v : R} (hc : 0 < c) (hv : thermodynamic F v) :
    limit (dilationGap B root c F X) (-36*v*c^2) := by
  have h₁ := Compact.mul (fixed (a := (-1:R))) (nearLimitEquiv.mpr hv.2)
  have h₂ := nearPowers (Compact.mul (fixed (a := c)) (nearSecant hr hc)) 2
  have ht := nearLimitEquiv.mp (Compact.mul h₁ h₂)
  rw [show (-1:R)*v*(c*6)^2 = -36*v*c^2 by grind] at ht
  intro d hd
  obtain ⟨N,hN⟩ := ht d hd
  refine ⟨N+2,?_⟩
  intro n hn
  rw [dilationGap,stretchCost hr hb (by omega) (hm n) (hx n).1 (hx n).2 hc]
  exact hN n (by omega)

theorem dilationLimitIff {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {X : Nat → Config R} (hx : GroundSequence B F X) {c : R} (hc : 0 < c) :
    limit (dilationGap B root c F X) (-36*eStar B*c^2) ↔ sharpBulk B := by
  obtain ⟨v,hv⟩ := thermodynamicLimit hr hb hm
  rw [bulkIff hr hb hm hv]
  constructor
  · intro h
    have hl := dilationLimit hr hb hm hx hc hv
    have h1 := limitOrder h hl (fun _ => le_refl _)
    have h2 := limitOrder hl h (fun _ => le_refl _)
    apply cancelEq (OrderedRing.mul_pos hc hc)
    grind
  · intro h
    rw [← h]
    exact dilationLimit hr hb hm hx hc hv

theorem appendixF7Cost {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {X : Nat → Config R} (hx : GroundSequence B F X)
    (hs : sharpBulk B) :
    ∃ v, limit (dilationGap B root (1/20) F X) v ∧ 3043903 < 10^7*v ∧
      10^7*v < 3043969 ∧ Eventually (fun n => dilationGap B root (1/20) F X n < 1) := by
  have h := (dilationLimitIff hr hb hm hx (by grind : (0:R) < 1/20)).mpr hs
  have ⟨h1,h2⟩ := dilationDigits hb
  refine ⟨_,h,h1,h2,?_⟩
  obtain ⟨N,hN⟩ := h (1/2) (by grind)
  exact ⟨N,fun n hn => by have := close_upper (hN n hn); grind⟩

end
end PlanarLJ.Analysis
