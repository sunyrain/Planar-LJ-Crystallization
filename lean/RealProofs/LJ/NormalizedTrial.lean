import LJ.DirectTrial
/-! The exact displacement formula on page 50, including division by b.
This is a statement about the displayed convergent series. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def trialSeriesTerm (B : Bulk R) (ν p : P R) :=
  if 0 < dot p ν then stripWidth (dot p ν) *
    (lj (alpha B) (norm2 (plusP p (scale tTrial ν)))-lj (alpha B) (norm2 p)) else 0

theorem actualDisplacement (p : P R) {ν : P R} (hu : unit ν) (t : R) :
    norm2 (plusP p (scale t ν)) = norm2 p+(2*t*dot p ν+t^2) := by
  have h := congrArg (fun z : R => t^2*z) (show norm2 ν = 1 from hu)
  simp only [norm2,plusP,scale,dot] at *
  grind

theorem appendixE2Series {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (fun j => (1/B.b)*boxSum B.b (trialSeriesTerm B ν) j) v ∧
      v < -(61/100000) := by
  obtain ⟨a,ha,h⟩ := directTrialLimit hr hb hu
  have he : trialSeriesTerm B ν = trialTerm B ν := by
    funext p
    simp only [trialSeriesTerm,trialTerm,actualDisplacement p hu]
  have h1 := boxTimes ha (1/B.b)
  unfold boxSum at *
  simp only [sum_mul] at h1
  rw [he]
  refine ⟨_,h1,?_⟩
  have h2 := congrArg (fun x => x*a) (divCancel 1 _ hb.1)
  have h3 := congrArg (fun x => x*B.b) (divCancel (61:R) 100000 (by grind))
  apply Classical.byContradiction; intro hn
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : -(61/100000) ≤ 1/B.b*a) (Preorder.le_of_lt hb.1)
  grind

end
end PlanarLJ.Analysis
