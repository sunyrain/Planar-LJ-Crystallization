import LJ.Outer
/-! Passing from (18) to (21) without a reverse estimate in the particle
number. First use a slightly smaller length, then fill from below. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


/-- Consequence needed from the polygonal construction and the area
identity for active facets. No optimizer, exact count, or bound involving
the limiting surface constant occurs here. -/
def PolygonTests18 (B : Bulk R) (c : P R → R) : Prop :=
  ∀ g V, FiniteOuter c g → limit (areaGrid g) V → 0 < V →
    ∀ d : R, 0 < d → ∃ L : R, ∀ T : R, L ≤ T → 0 < T →
      ∃ m : Nat, ∃ X : Config R, admissible m X ∧
        (V-d)*T^2 ≤ B.b*natR m ∧ B.b*natR m ≤ (V+d)*T^2 ∧
        energy B X - natR m * eStar B ≤ (2*V+d)*T

theorem scalingChoice {root : R → R} (hr : RealField R root)
    {b A d : R} (hb : 0 < b) (ha : 0 < A) (hd : 0 < d) :
    ∃ e t : R, 0 < e ∧ 0 < t ∧ (A+2*e)*t^2 = b ∧
    3*e ≤ A*d^2 ∧ (2*A+3*e)*t ≤ 2*root (A*b)+d := by
  have hr0 := rootPos hr (OrderedRing.mul_pos ha hb)
  have hr1 := (hr.2.2.1 _ (Preorder.le_of_lt (OrderedRing.mul_pos ha hb))).2
  have h1 := OrderedRing.mul_pos ha (OrderedRing.mul_pos hd hd)
  have h2 := OrderedRing.mul_pos ha hd
  obtain ⟨e,he,h3,h4⟩ : ∃ e : R, 0 < e ∧ 3*e ≤ A*d^2 ∧ 3*e*root (A*b) ≤ A*d := by
    let u := A*d^2/3
    let v := (A*d)/(3*root (A*b))
    have hu : 0 < u := positiveRatio (by grind) (by grind)
    have hv : 0 < v := positiveRatio h2 (by grind)
    have h₁ : 3*u = A*d^2 := divCancel _ _ (by grind)
    have h₂ : 3*root (A*b)*v = A*d := divCancel _ _ (by grind)
    by_cases h : u ≤ v
    · have := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt hr0)
      exact ⟨u,hu,by grind,by grind⟩
    · exact ⟨v,hv,by grind,by grind⟩
  let t := root (b/(A+2*e))
  have hp : 0 < A+2*e := by grind
  have ht : 0 < t := rootPos hr (positiveRatio hb hp)
  have ht' : (A+2*e)*t^2 = b := by
    have h : t*t = b/(A+2*e) := (hr.2.2.1 _ (Preorder.le_of_lt (positiveRatio hb hp))).2
    rw [show t^2=t*t by grind,h,divCancel _ _ hp]
  have h5 : A*t ≤ root (A*b) := by
    apply rootCompare (Preorder.le_of_lt hr0)
    have h6 := congrArg (fun z => A*z) ht'
    have h7 := OrderedRing.mul_nonneg
      (Preorder.le_of_lt (OrderedRing.mul_pos ha he)) (squareAlways t)
    grind
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left h5 (Preorder.le_of_lt he)
  have h7 : 3*e*t ≤ d := by apply posCancel ha; grind
  exact ⟨e,t,he,ht,ht',h3,by grind⟩

theorem countChoice {A b e t r V d : R} {m n : Nat}
    (hb : 0 < b) (he : 0 < e)
    (ht : (A+2*e)*t^2 = b) (hd : 3*e ≤ A*d^2)
    (hr : r*r = natR n) (hl : A ≤ V) (hu : V ≤ A+e)
    (h1 : (V-e)*(t*r)^2 ≤ b*natR m) (h2 : b*natR m ≤ (V+e)*(t*r)^2) :
    m ≤ n ∧ (natR (n-m):R) ≤ d^2*natR n := by
  have hn := natNonneg (R := R) n
  have h3 := congrArg (fun z => z*r^2) ht
  have h4 := congrArg (fun z => b*z) hr
  have h5 : (A+2*e)*(t*r)^2 = b*natR n := by grind
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right hu (squareAlways (t*r))
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right hl (squareAlways (t*r))
  have h8 : (natR m:R) ≤ natR n := by apply posCancel hb; grind
  have hm : m ≤ n := by
    apply Classical.byContradiction; intro h
    have := natOrder (R := R) (by omega : n+1 ≤ m)
    rw [embedSucc] at this; grind
  refine ⟨hm,?_⟩
  have heq : (natR (n-m):R)+natR m = natR n := by rw [← natAdd,show n-m+m=n by omega]
  have h9 := OrderedRing.mul_le_mul_of_nonneg_right hd (squareAlways (t*r))
  have h10 := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (squareAlways (t*r*d))
  have h11 := congrArg (fun z => z*d^2) h5
  have h12 := congrArg (fun z => b*z) heq
  apply posCancel hb
  grind

theorem underfilledFrom18 {B : Bulk R} {root : R → R} {S : Surface R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hp : PolygonTests18 B S.c) : Underfilled B root S := by
  intro d hd
  obtain ⟨e,t,he,ht,ht',he',hc⟩ := scalingChoice hr hb.1 hs.2.1 hd
  obtain ⟨g,V,hg,hV,h1,h2⟩ := outerArea hr hs.2.2.2 he
  have ha := hs.2.1
  obtain ⟨L,hL⟩ := hp g V hg hV (by grind) e he
  obtain ⟨N,hN⟩ := rootLarge hr (L/t)
  refine ⟨N+1,?_⟩
  intro n hn
  have hn' := rootPos hr (natPos (by omega : 0 < n))
  have h3 := OrderedRing.mul_lt_mul_of_pos_left (hN n (by omega)) ht
  rw [divCancel L t ht] at h3
  obtain ⟨m,X,hx,h4,h5,h6⟩ := hL _ (Preorder.le_of_lt h3) (OrderedRing.mul_pos ht hn')
  have h7 := (hr.2.2.1 _ (natNonneg (R := R) n)).2
  have hh := countChoice hb.1 he ht' he' h7 h1 h2 h4 h5
  refine ⟨m,hh.1,hh.2,X,hx,?_⟩
  have h8 := OrderedRing.mul_le_mul_of_nonneg_right h2 (Preorder.le_of_lt (OrderedRing.mul_pos ht hn'))
  have h9 := OrderedRing.mul_le_mul_of_nonneg_right hc (Preorder.le_of_lt hn')
  unfold leading
  grind

theorem equation21 {B : Bulk R} {root : R → R} {S : Surface R} {F : Nat → R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hm : ∀ n, minimum B n (F n)) (hp : PolygonTests18 B S.c) (d : R) (hd : 0 < d) :
    Eventually (fun n => excess B root F n < leading B root S + d) :=
  recoveryUpper hr hb (underfilledFrom18 hr hb hs hp) hm d hd

end
end PlanarLJ.Analysis
