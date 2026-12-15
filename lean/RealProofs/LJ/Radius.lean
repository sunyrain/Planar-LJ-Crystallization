import LJ.MomentTail
/-! Section 5, equations (19) and (20). Sum over three rotated normals
on one and the same coefficient box, without any symmetric-cutoff error.
The half-plane comparison with the cell cost is a separate hypothesis. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def directionalMoment (B : Bulk R) (ν p : P R) :=
  modR (dot p ν) * frozenWeight B p

def FrozenComparison (B : Bulk R) (c : P R → R) : Prop :=
  ∀ x, wulff c x → ∀ ν, unit ν → ∀ d : R, 0 < d → Eventually (fun k =>
    4*B.b*dot x ν ≤ boxSum B.b (directionalMoment B ν) k + d)

theorem normNonnegative (p : P R) : 0 ≤ norm2 p := by
  have := squareAlways p.1
  have := squareAlways p.2
  unfold norm2 dot
  grind

theorem turnNormal {b : R} (hb : 4*b*b = 3) (p : P R) {ν : P R} (hu : unit ν) :
    orbitEq (dot p ν) (dot p (spin b ν)) (norm2 p) := by
  have he : dot p (spin b ν) = dot p ν - dot (spin b p) ν := by
    simp only [dot,spin]; grind
  rw [he]
  have := projectedOrbit hb p hu
  unfold orbitEq at *
  grind

theorem thirdNormal {b : R} (hb : 4*b*b = 3) (p ν : P R) :
    dot p (spin b (spin b ν)) = dot p (spin b ν)-dot p ν := by
  rw [spinSecond hb]
  simp only [dot,csub]
  grind

theorem threeNormals {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {ν : P R} (hu : unit ν) (p : P R) :
    directionalMoment B ν p + directionalMoment B (spin B.b ν) p +
    directionalMoment B (spin B.b (spin B.b ν)) p ≤ 2*radialMoment B root p := by
  obtain ⟨h0,h1⟩ := hr.2.2.1 _ (normNonnegative p)
  have h2 := orbitAbs (turnNormal hb.2.1 p hu) h0 (by rw [h1]; exact le_refl _)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2
    (show 0 ≤ frozenWeight B p from (Compact.absBounds _).2.2)
  unfold directionalMoment radialMoment
  rw [thirdNormal hb.2.1]
  grind

theorem threeCutoffs {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {ν : P R} (hu : unit ν) (k : Nat) :
    boxSum B.b (directionalMoment B ν) k + boxSum B.b (directionalMoment B (spin B.b ν)) k +
    boxSum B.b (directionalMoment B (spin B.b (spin B.b ν))) k ≤
      2*boxSum B.b (radialMoment B root) k := by
  unfold boxSum
  rw [← sum_add,← sum_add,← sum_mul]
  exact sumCompare _ _ _ (fun p _ => threeNormals hr hb hu p)

theorem areaBaseLower {B : Bulk R} (hb : B.correct) : 866 < 1000*B.b := by
  have h := hb.1
  have h1 := hb.2.1
  apply Classical.byContradiction
  intro hn
  have := squareMono (by grind : 0 ≤ 1000*B.b) (by grind : 1000*B.b ≤ 866)
  grind

theorem directionalCap {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) (hf : FrozenComparison B c)
    {x ν : P R} (hx : wulff c x) (hu : unit ν) :
    5000*dot x ν < 7333 := by
  have hs := spinUnit hb.2.1 hu
  have hw := (spinBody hr hb hc x).mpr hx
  have hw' := (spinBody hr hb hc _).mpr hw
  let d : R := 1/100000
  have hd : 0 < d := by unfold d; grind
  obtain ⟨k,hk⟩ := hf x hx ν hu d hd
  obtain ⟨j,hj⟩ := hf _ hw _ hs d hd
  obtain ⟨i,hi⟩ := hf _ hw' _ (spinUnit hb.2.1 hs) d hd
  let l := i+j+k+22
  have h1 := hk l (by unfold l; omega)
  have h2 := hj l (by unfold l; omega)
  have h3 := hi l (by unfold l; omega)
  rw [spinDot hb.2.1] at h2
  rw [spinDot hb.2.1,spinDot hb.2.1] at h3
  have h4 := threeCutoffs hr hb hu l
  have h5 := momentCap hr hb (show 22 ≤ l by unfold l; omega)
  have h6 : 100000*d = 1 := divCancel _ _ (by grind)
  apply Classical.byContradiction
  intro hn
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right
    (Preorder.le_of_lt (areaBaseLower hb)) (by grind : 0 ≤ dot x ν)
  grind

theorem circumradius {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) (hf : FrozenComparison B c)
    {x : P R} (hx : wulff c x) :
    5000*root (norm2 x) < 7333 ∧ 15*root (norm2 x) < 22 := by
  by_cases he : x = origin
  · rw [he,normOrigin]
    have h1 := (hr.2.2.1 _ (le_refl 0)).2
    have h2 := rootCompare (by grind : (0:R) ≤ 0) (by grind : root 0 * root 0 ≤ 0*0)
    grind
  have hp := squarePos x origin he
  rw [distZero] at hp
  have hr0 := rootPos hr hp
  have h1 := (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  let a := 1/root (norm2 x)
  have h2 : root (norm2 x)*a = 1 := divCancel _ _ hr0
  have h3 : unit (scale a x) := by
    have := congrArg (fun y : R => y^2) h2
    rw [unit,normScale,← h1]
    grind
  have h4 : dot x (scale a x) = root (norm2 x) := by
    have he : dot x (scale a x) = a*norm2 x := by simp only [dot,scale,norm2]; grind
    rw [he]
    have := congrArg (fun y : R => root (norm2 x)*y) h2
    have := congrArg (fun y : R => a*y) h1
    grind
  have := directionalCap hr hb hc hf hx h3
  grind

end
end PlanarLJ.Analysis
