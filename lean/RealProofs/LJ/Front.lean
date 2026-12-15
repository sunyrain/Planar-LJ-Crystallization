import LJ.Geometry
import LJ.DistanceOptimum
/-!
Sections 7.3–7.6. A certificate describes the finite data produced by a
polygonal front on regular time intervals and at exceptional times.
Existence of a front with these data is a separate geometric problem.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PlanarLJ.Geometry

/-- End-point data for one crossing. The branch is supplied by the last
shortest-path segment, through either side or on the interface. -/
structure CrossingData (s t rate : R) where
  l : R
  D : R
  G : R
  ti : R
  tj : R
  a : R → R
  b : R → R
  Li : R
  Lj : R
  Ui : R
  Uj : R
  speed : 0 < l
  cap : l ≤ D
  bottomI : a ti = 0
  bottomJ : b tj = 0
  matched : ∀ z, a z - b z ≤ G
  offset : D*(tj-ti) ≤ G
  leftLip : ∀ z, ti ≤ z → a z - a ti ≤ D*(z-ti)
  rightLip : ∀ z, z ≤ tj → b tj - b z ≤ D*(tj-z)
  minI : LeftMin a l ti Li
  minJ : LeftMin b l tj Lj
  maxI : RightMax a l ti Ui
  maxJ : RightMax b l tj Uj
  valueI : Li ≤ score a l s ∧ score a l s ≤ Ui
  valueJ : Lj ≤ score b l t ∧ score b l t ≤ Uj
  arrival : score a l s = Li ∨ score b l t = Uj ∨ Li = Ui ∨ Lj = Uj
  derivative : l * rate = a s - b t - G

theorem crossingDerivative {s t v : R} (C : CrossingData s t v) : v ≤ s-t := by
  have h := halfLineComparison C.cap C.bottomI C.bottomJ C.matched C.offset
    C.leftLip C.rightLip C.minI C.minJ C.maxI C.maxJ
  exact rateBound C.speed (branchBound h.1 h.2 C.valueI C.valueJ C.arrival) C.derivative

/-- One directed loop segment at a time, retaining the parameter lift. -/
inductive Crossings (R : Type) [Field R] [LE R] [LT R] : R → R → R → Prop where
  | nil (s : R) : Crossings R s s 0
  | step {s t u v w : R} (data : CrossingData s t v) (rest : Crossings R t u w) :
      Crossings R s u (v+w)

theorem crossingChain {s t v : R} (h : Crossings R s t v) : Chain R s t v := by
  induction h with
  | nil s => exact Chain.empty s
  | step C _ ih => exact Chain.step (crossingDerivative C) ih

/-- Each regular interval has at least one surviving loop. -/
inductive LoopRates (A : R) : R → Prop where
  | one {s v : R} (loop : Crossings R s (s+2*A) v) : LoopRates A v
  | more {s v w : R} (loop : Crossings R s (s+2*A) v) (rest : LoopRates A w) :
      LoopRates A (v+w)

theorem rateForAllLoops {A v : R} (hA : 0 < A) (h : LoopRates A v) : v ≤ -(2*A) := by
  induction h with
  | one loop => exact oneTurn (crossingChain loop)
  | more loop _ ih =>
    have := oneTurn (crossingChain loop)
    grind

/-- P is initial energy, V total area loss, J budget for positive perimeter
jumps and U budget for area jumps. Regular area loss integrates an affine
exterior energy exactly, using its values at the two ends. -/
inductive History (A : R) : R → R → R → R → Prop where
  | terminal {p : R} (hp : 0 ≤ p) : History A p 0 0 0
  | regular {p q dt e f v a V J U : R}
      (ht : 0 < dt) (left : 0 ≤ e ∧ e ≤ p) (right : 0 ≤ f ∧ f ≤ q)
      (rate : LoopRates A v) (slope : q = p+dt*v) (loss : 2*a = dt*(e+f))
      (rest : History A q V J U) : History A p (a+V) J U
  | jump {p q a j u V J U : R}
      (hp : 0 ≤ p) (hj : 0 ≤ j) (hu : 0 ≤ u)
      (perimeter : q ≤ p+j) (area : 0 ≤ a ∧ a ≤ u)
      (rest : History A q V J U) : History A p (a+V) (j+J) (u+U)

theorem historyNonnegative {A p V J U : R} (h : History A p V J U) :
    0 ≤ p ∧ 0 ≤ J ∧ 0 ≤ U := by
  induction h with
  | terminal hp => grind
  | regular ht left right rate slope loss rest ih => grind
  | jump hp hj hu perimeter area rest ih => grind

theorem regularStep {A p q dt e f v a J : R} (hA : 0 < A)
    (ht : 0 < dt) (left : 0 ≤ e ∧ e ≤ p) (right : 0 ≤ f ∧ f ≤ q)
    (rate : LoopRates A v) (slope : q = p+dt*v) (loss : 2*a = dt*(e+f))
    (hj : 0 ≤ J) : 4*A*a + (q+J)^2 ≤ (p+J)^2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (rateForAllLoops hA rate)
    (Preorder.le_of_lt ht)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : e+f ≤ p+q+2*J) (Preorder.le_of_lt ht)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (Preorder.le_of_lt hA)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : 2*A*dt ≤ p-q)
    (by grind : 0 ≤ p+q+2*J)
  have h5 := congrArg (fun t : R => A*t) loss
  grind

theorem historyBound {A p V J U : R} (hA : 0 < A) (h : History A p V J U) :
    4*A*(V-U) ≤ (p+J)^2 := by
  induction h with
  | @terminal p hp =>
    have := squareAlways (p+(0:R))
    grind
  | regular ht left right rate slope loss rest ih =>
    have hh := regularStep hA ht left right rate slope loss (historyNonnegative rest).2.1
    grind
  | @jump p q a j u V J U hp hj hu perimeter area rest ih =>
    obtain ⟨hq,hj',_⟩ := historyNonnegative rest
    have hs := squareMono (by grind : 0 ≤ q+J) (by grind : q+J ≤ p+(j+J))
    have ha := OrderedRing.mul_le_mul_of_nonneg_left area.2 (Preorder.le_of_lt hA)
    grind

/-- The regularization and density statements needed for (22) and (32).
Both the area lost at exceptional times and any positive cost jumps count
against the tolerance. The definition contains no isoperimetric inequality. -/
def FrontApproximation (A b P : R) : Prop :=
  ∀ d : R, 0 < d → ∃ p V J U, History A p V J U ∧ b-d ≤ V-U ∧ p+J ≤ P+d

theorem frontLimit {A b P : R} (hA : 0 < A) (h : FrontApproximation A b P) :
    0 ≤ P ∧ 4*A*b ≤ P^2 := by
  have hP : 0 ≤ P := by
    apply Classical.byContradiction
    intro hn
    have ht := twiceHalf (-P)
    obtain ⟨p,V,J,U,hh,_,hc⟩ := h (-P/2) (by grind)
    have := historyNonnegative hh
    grind
  refine ⟨hP,?_⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨d,hd,hd',hsmall⟩ := smallStep (by grind : 0 < 4*A*b-P^2)
    (by grind : 0 ≤ 4*A+2*P+1)
  obtain ⟨p,V,J,U,hh,hv,hc⟩ := h d hd
  have h₁ := historyNonnegative hh
  have h₂ := historyBound hA hh
  have h₃ := squareMono (by grind : 0 ≤ p+J) hc
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left hv (Preorder.le_of_lt hA)
  have h₅ := OrderedRing.mul_nonneg (Preorder.le_of_lt hd) (by grind : 0 ≤ 1-d)
  grind

theorem isoperimetryFromFront {root : R → R} (hr : RealField R root) {A b P : R}
    (hA : 0 < A) (hb : 0 < b) (h : FrontApproximation A b P) :
    2*root (A*b) ≤ P := by
  have ⟨hp,hb'⟩ := frontLimit hA h
  have ⟨_,he⟩ := hr.2.2.1 _ (Preorder.le_of_lt (OrderedRing.mul_pos hA hb))
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (by grind : 0 < 2*root (A*b)-P)
    (by grind : 0 < 2*root (A*b)+P)
  grind

end
end PlanarLJ.Analysis
