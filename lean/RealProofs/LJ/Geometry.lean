import Std

/-!
Projected comparisons in §§6.2–7.5.
Let a,b be the scalar projections n·T_i, n·T_j. Let D = 1/m.
The parameters ti,tj are the bottom parameters. No existence of a
front, of support points, or of a polygonal partition is assumed globally.
-/
namespace PlanarLJ.Geometry
open Std Lean.Grind
variable {R : Type u} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def score (a : R → R) (l s : R) : R := a s - l*s

def LeftMin (a : R → R) (l t v : R) : Prop :=
  (∀ s, s ≤ t → v ≤ score a l s) ∧ (∃ s, s ≤ t ∧ v = score a l s)

def RightMax (a : R → R) (l t v : R) : Prop :=
  (∀ s, t ≤ s → score a l s ≤ v) ∧ (∃ s, t ≤ s ∧ v = score a l s)

/-- Lemma 8. Only the needed one-sided forms of the Lipschitz bounds appear. -/
theorem halfLineComparison {a b : R → R} {l D G ti tj Li Lj Ui Uj : R}
    (hd : l ≤ D) (h0 : a ti = 0) (h1 : b tj = 0)
    (equalParameter : ∀ s, a s - b s ≤ G) (shift : D*(tj-ti) ≤ G)
    (la : ∀ s, ti ≤ s → a s - a ti ≤ D*(s-ti))
    (lb : ∀ s, s ≤ tj → b tj - b s ≤ D*(tj-s))
    (mi : LeftMin a l ti Li) (mj : LeftMin b l tj Lj)
    (xi : RightMax a l ti Ui) (xj : RightMax b l tj Uj) :
    Li - Lj ≤ G ∧ Ui - Uj ≤ G := by
  constructor
  · obtain ⟨s,hst,hs⟩ := mj.2
    unfold score at hs
    by_cases h : s ≤ ti
    · have t := mi.1 s h
      have e := equalParameter s
      unfold score at t
      grind
    · have hst' : 0 ≤ s-ti := by grind
      have t := mi.1 ti (by exact le_refl ti)
      have w := lb s hst
      have q := OrderedRing.mul_le_mul_of_nonneg_right hd hst'
      unfold score at t
      grind
  · obtain ⟨s,hst,hs⟩ := xi.2
    unfold score at hs
    by_cases h : tj ≤ s
    · have t := xj.1 s h
      have e := equalParameter s
      unfold score at t
      grind
    · have hst' : 0 ≤ tj-s := by grind
      have t := xj.1 tj (by exact le_refl tj)
      have w := la s hst
      have q := OrderedRing.mul_le_mul_of_nonneg_right hd hst'
      unfold score at t
      grind

/-- (29), assuming the bounds from Lemma 8 and the final-segment rule.
    The third alternative means the path follows the interface. -/
theorem branchBound {Li Lj Ui Uj ki kj G : R}
    (l : Li - Lj ≤ G) (r : Ui - Uj ≤ G)
    (hi : Li ≤ ki ∧ ki ≤ Ui) (hj : Lj ≤ kj ∧ kj ≤ Uj)
    (path : ki = Li ∨ kj = Uj ∨ Li = Ui ∨ Lj = Uj) :
    ki - kj ≤ G := by grind

/-- Without a branch constraint, the two separate bounds in (26) do
    not imply (29). This checks the necessity of the shortest-path step. -/
theorem noIndependentExtrema :
    ∃ L U i j : Int, L ≤ i ∧ i ≤ U ∧ L ≤ j ∧ j ≤ U ∧
      L - L ≤ 0 ∧ U - U ≤ 0 ∧ 0 < i-j := by
  exact ⟨0,1,1,0,by decide⟩

/-- Convert (29) to (30). The derivative is specified by l*rate rather
    than by division. -/
theorem rateBound {l rate a b si sj G : R} (hl : 0 < l)
    (hscore : (a-l*si) - (b-l*sj) ≤ G)
    (hrate : l * rate = a-b-G) : rate ≤ si-sj := by
  apply Classical.byContradiction
  intro hn
  have hr : si-sj < rate := by grind
  have h := OrderedRing.mul_lt_mul_of_pos_left hr hl
  grind

/-- A finite chain of crossings with successive lifted parameters. -/
inductive Chain (R : Type u) [CommRing R] [LE R] : R → R → R → Prop where
  | empty (s : R) : Chain R s s 0
  | step {s u t a c : R} (h : a ≤ s-u) (rest : Chain R u t c) :
      Chain R s t (a+c)

theorem telescoping {s t v : R} (chain : Chain R s t v) : v ≤ s-t := by
  induction chain with
  | empty s => grind
  | step h rest ih => grind

/-- Per-loop estimate, conditional on the winding increment of 2A. -/
theorem oneTurn {s A v : R} (h : Chain R s (s+2*A) v) : v ≤ -(2*A) := by
  have ht := telescoping h
  grind

/-- The mixed one-sided cost comparison in §7.5. -/
theorem exceptionalJump {hi hj G : R} (h : hj-hi ≤ G) :
    hj ≤ hi+G := by grind

/-- Algebraic part of integration in §7.6 for one interval of length dt.
    area4A is 4A times the area removed, and the envelope drops by 2A dt.
    The integral inequality itself is an explicit input. -/
theorem sweptBudget {p q A dt area4A : R}
    (hend : q = p - 2*A*dt)
    (hloss : area4A ≤ 4*A*(p*dt - A*dt*dt)) :
    area4A + q*q ≤ p*p := by
  have hi : 4*A*(p*dt - A*dt*dt) + q*q = p*p := by grind
  grind
end PlanarLJ.Geometry
