import LJ.Budget
/-!
Direct trial calculation from page 50. Pair changes use precisely the
paper's strip width min(1,x). No Taylor expansion, pressure assumption,
or assumption on the value of a lattice sum is needed.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def stripWidth (x : R) := if 1 < x then 1 else x
def trialTerm (B : Bulk R) (ν p : P R) :=
  let x := dot p ν
  let n := norm2 p
  if 0 < x then stripWidth x *
    (lj (alpha B) (n+(2*tTrial*x+tTrial^2))-lj (alpha B) n) else 0

def linearTerm (B : Bulk R) (ν p : P R) := stress B ν p - layerTerm B ν p

theorem widthBounds {x : R} (hx : 0 < x) :
    0 ≤ stripWidth x ∧ stripWidth x ≤ 1 ∧
      x^2-lostProjection x = stripWidth x*x := by
  unfold stripWidth lostProjection
  split <;> grind

theorem farTrialBudget {B : Bulk R} (hb : B.correct) {n : R} (hn : 2 ≤ n) :
    2*radialSlope (alpha B) n ≤ 13*(1/n^3) := by
  have hp := cubePos (by grind : 0 < n)
  obtain ⟨h1,h2⟩ := slopeLimits hb hn
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hn (OrderedRing.mul_nonneg
    (Preorder.le_of_lt hp) h1)
  apply posCancel hp
  have := divCancel 1 _ hp
  grind

theorem farTrial {B : Bulk R} (hb : B.correct) {n x : R} (hn : 2 ≤ n) (hx : 0 < x) :
    let t := (tTrial:R)
    let a := radialSlope (alpha B) n
    let diff := lj (alpha B) (n+(2*t*x+t^2)) - lj (alpha B) n
    0 ≤ stripWidth x*diff ∧ stripWidth x*diff ≤
      t*(a*posSq x-a*lostProjection x) + t^2*trialCoeff n x := by
  let t := (tTrial:R)
  let d := 2*t*x+t^2
  have ht : 0 < t := trialPos
  have h0 := squareAlways t
  have hd : 0 ≤ d := by have := OrderedRing.mul_pos ht hx; unfold d; grind
  obtain ⟨h1,h2⟩ := shiftedFarPair hb hn hd
  obtain ⟨h3,h4,h5⟩ := widthBounds hx
  have h6 := OrderedRing.mul_le_mul_of_nonneg_left h2 h3
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right h4
    (OrderedRing.mul_nonneg (slopeLimits hb hn).1 h0)
  have h8 := OrderedRing.mul_le_mul_of_nonneg_right (farTrialBudget hb hn) h0
  have he : 4*trialCoeff n x = 13*(1/n^3) := by
    rw [trialCoeff,if_pos hx,if_neg (by grind)]
    exact divCancel _ _ (by grind)
  have h9 := congrArg (fun z : R => z*t^2) he
  have h10 := congrArg (fun z : R => z*t*radialSlope (alpha B) n) h5
  refine ⟨OrderedRing.mul_nonneg h3 h1,?_⟩
  dsimp only
  rw [posSq,if_pos hx]
  unfold d t at *
  grind

theorem trialTermBounds {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {p : P R} (hp : Lattice B.b p) :
    -3*zterm 3 p ≤ trialTerm B ν p ∧
    trialTerm B ν p ≤ tTrial*linearTerm B ν p + tTrial^2*budgetTerm ν p := by
  have hz := termNonneg 3 p (Or.inl rfl)
  by_cases hx : 0 < dot p ν
  · have hn : p ≠ origin := by intro he; rw [he,dotOrigin] at hx; grind
    simp only [trialTerm,if_pos hx,linearTerm,stress,layerTerm,budgetTerm]
    rcases firstOrLarger hb.2.1 hp hn with h|h
    · have hl := (orbitLengths (projectedOrbit hb.2.1 p hu)).1
      have hm := rootCompare (by grind : (0:R) ≤ 1) (by grind : dot p ν*dot p ν ≤ 1*1)
      have h₀ : ¬1 < dot p ν := by grind
      have ht := shiftedNearPair hb (Preorder.le_of_lt hx) hm
      have hp' := squareMono (Preorder.le_of_lt hx) hm
      have h1 := (unitSlope hb).1
      have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (squareAlways (dot p ν))
      have h3 := OrderedRing.mul_le_mul_of_nonneg_left
        (by grind : -1 ≤ radialSlope (alpha B) 1*(dot p ν)^2)
        (Preorder.le_of_lt (trialPos (R := R)))
      have h4 := trialValue (R := R)
      have h5 := congrArg (fun z : R => z^2) h4
      have h6 : (tTrial:R)^2 ≤ 1 := by
        have := squareMono (Preorder.le_of_lt trialPos) (by grind : (tTrial:R) ≤ 1)
        grind
      rw [h,(unitZ h).1,stripWidth,if_neg h₀,trialCoeff,if_pos hx,if_pos rfl,
        posSq,if_pos hx,lostProjection,if_neg h₀]
      exact ⟨by grind,by have := ht.2; grind⟩
    · have hh := farTrial hb h hx
      exact ⟨le_trans (by grind) hh.1,hh.2⟩
  · have h' : ¬ 1 < dot p ν := by grind
    simp only [trialTerm,if_neg hx,linearTerm,stress,layerTerm,budgetTerm,trialCoeff,
      posSq,lostProjection,if_neg h']
    grind

theorem trialDom {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    dominatesZ B.b (fun p => trialTerm B ν p + 3*zterm 3 p) 60 := by
  refine ⟨by grind,?_⟩
  intro p hp
  have ⟨h1,h2⟩ := trialTermBounds hb hu hp
  have h3 := ((stressDom hb hu).2 p hp).2
  have h4 := (layerBounds hb hu hp).1
  have h5 := ((budgetDom hb hu).2 p hp).2
  have h6 := termNonneg 3 p (Or.inl rfl)
  have h7 : linearTerm B ν p ≤ 13*zterm 3 p := by unfold linearTerm; grind
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left h7 (Preorder.le_of_lt trialPos)
  have h9 := OrderedRing.mul_le_mul_of_nonneg_left h5 (squareAlways tTrial)
  have ht := trialValue (R := R)
  have hh := congrArg (fun z : R => z*zterm 3 p) ht
  have hh' := congrArg (fun z : R => z^2*zterm 3 p) ht
  grind

theorem directTrialLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (boxSum B.b (trialTerm B ν)) v ∧ 100000*v < -61*B.b := by
  obtain ⟨a,ha⟩ := latticeSumExists hr hb (trialDom hb hu)
  have h3 : limit (boxSum B.b (zterm 3)) B.z6 := hb.2.2.2.2.1
  have hv : limit (boxSum B.b (trialTerm B ν)) (a-3*B.z6) := by
    apply boxReplace (boxSub ha (boxTimes h3 3))
    intro p _
    dsimp only
    grind
  obtain ⟨g,hg,h1,h2⟩ := appendixE4a hr hb hu
  obtain ⟨w,hw,h3'⟩ := totalBudget hr hb hu
  have h4 : limit (boxSum B.b (layerTerm B ν)) g := hg
  have hl := boxSub (normalStressZero hr hb hu) h4
  have h5 := boxAdd (boxTimes hl tTrial) (boxTimes hw (tTrial^2))
  have h6 := boxOrder hv h5 (fun _ hp => (trialTermBounds hb hu hp).2)
  have h7 := trialSaving hb h2 (Preorder.le_of_lt h3')
  exact ⟨_,hv,by grind⟩

end
end PlanarLJ.Analysis
