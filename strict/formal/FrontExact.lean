import LJ.Front

/-!
The algebraic history condition in LJ.Front is exactly a scalar inequality.
The reverse implication uses a synthetic history, with no extra properties
of a geometrically evolving partition. This does not prove the inequality
for physical partitions: that is the mathematical content of the front argument.
-/
namespace PlanarLJ.Strict

open Std Lean.Grind PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.Geometry
open PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private def straightRecord {A : R} (hA : 0 < A) : CrossingData 0 (2*A) (-(2*A)) where
  l := 1
  D := 1
  G := 2*A
  ti := 0
  tj := 2*A
  a := fun _ => 0
  b := fun _ => 0
  Li := 0
  Lj := -(2*A)
  Ui := 0
  Uj := -(2*A)
  speed := by grind
  cap := by grind
  bottomI := rfl
  bottomJ := rfl
  matched := by intro z; grind
  offset := by grind
  leftLip := by intro z hz; grind
  rightLip := by intro z hz; grind
  minI := by
    unfold LeftMin score
    exact ⟨by intro s hs; grind,0,by grind,by grind⟩
  minJ := by
    unfold LeftMin score
    exact ⟨by intro s hs; grind,2*A,by grind,by grind⟩
  maxI := by
    unfold RightMax score
    exact ⟨by intro s hs; grind,0,by grind,by grind⟩
  maxJ := by
    unfold RightMax score
    exact ⟨by intro s hs; grind,2*A,by grind,by grind⟩
  valueI := by unfold score; grind
  valueJ := by unfold score; grind
  arrival := by unfold score; grind
  derivative := by grind

theorem extremal_rate {A : R} (hA : 0 < A) : LoopRates A (-(2*A)) := by
  have c := Crossings.step (straightRecord hA) (Crossings.nil (2*A))
  have d : Crossings R 0 (0+2*A) (-(2*A)) := by
    rw [show 0+2*A = 2*A by grind]
    rwa [show -(2*A)+0 = -(2*A) by grind] at c
  exact LoopRates.one d

theorem scalar_to_front {A b P : R} (hA : 0 < A) (hb : 0 < b)
    (hp : 0 ≤ P) (h : 4*A*b ≤ P^2) : FrontApproximation A b P := by
  have hpos := OrderedRing.mul_pos hA hb
  have hp' : 0 < P := by
    by_cases e : P = 0
    · rw [e] at h; grind
    · grind
  let t := P/(2*A)
  have ht : 0 < t := positiveRatio hp' (by grind)
  have he : 2*A*t=P := by
    have := divCancel P (2*A) (by grind)
    unfold t
    grind
  let a := t*P/2
  have ha : 2*a = t*P := by
    have := divCancel (t*P) 2 (by grind)
    unfold a
    grind
  have hl : b ≤ a := by
    have h1 := congrArg (fun x => x*P) he
    have h2 := congrArg (fun x => 2*A*x) ha
    apply posCancel (show 0 < 4*A by grind)
    grind
  have hist : History A P (a+0) 0 0 := by
    exact History.regular (p:=P) (q:=0) (dt:=t) (a:=a) (e:=P) (f:=0) ht ⟨hp,by grind⟩ ⟨by grind,by grind⟩
      (extremal_rate hA) (by grind) (by grind) (History.terminal (by grind))
  intro d hd
  exact ⟨P,a+0,0,0,hist,by grind,by grind⟩

theorem front_exact {A b P : R} (hA : 0 < A) (hb : 0 < b) :
    FrontApproximation A b P ↔ 0 ≤ P ∧ 4*A*b ≤ P^2 := by
  exact ⟨frontLimit hA,fun h => scalar_to_front hA hb h.1 h.2⟩

end
end PlanarLJ.Strict

#print axioms PlanarLJ.Strict.extremal_rate
#print axioms PlanarLJ.Strict.scalar_to_front
#print axioms PlanarLJ.Strict.front_exact
