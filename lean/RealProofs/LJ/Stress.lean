import LJ.Cycles
/-!
The zero-pressure identity used in Section 5.2 and Appendix E.2.
The one-sided sum tests normal stress against any unit vector.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def posSq (x : R) := if 0 < x then x^2 else 0

def stress (B : Bulk R) (ν p : P R) :=
  radialSlope (alpha B) (norm2 p) * posSq (dot p ν)

theorem positiveSplit (x : R) : posSq x + posSq (-x) = x^2 := by
  by_cases he : x=0
  · subst x; unfold posSq; split <;> split <;> grind
  unfold posSq
  split <;> split <;> grind

theorem firstOrLarger {b : R} (hb : 4*b*b = 3) {p : P R} (hp : Lattice b p)
    (hn : p ≠ origin) : norm2 p = 1 ∨ 2 ≤ norm2 p := by
  have hv := latticeSep hb hp (latticeOrigin _) hn
  rw [distZero] at hv
  obtain ⟨m,hm⟩ := latticeInt hb hp
  by_cases h : m ≤ 1
  · have := intSmallLe (R := R) h
    have : (intR 1:R) = 1 := by change (0:R)+1-0=1; grind
    left; grind
  · have := intSmallLe (R := R) (by omega : 2 ≤ m)
    have : (intR 2:R) = 2 := by change (0:R)+1+1-0=2; grind
    right; grind

theorem unitSlope {B : Bulk R} (hb : B.correct) :
    -1 ≤ radialSlope (alpha B) 1 ∧ 100*radialSlope (alpha B) 1 ≤ -76 := by
  have ⟨h1,h2⟩ := strictRatio hb
  have h3 := OrderedRing.mul_nonneg (by grind : 0 ≤ 100000*alpha B-106091)
    (by grind : 0 ≤ alpha B-1)
  have h4 := OrderedRing.mul_nonneg (by grind : 0 ≤ 1061-1000*alpha B)
    (by grind : 0 ≤ alpha B-1)
  have h5 : (1:R)^7 * radialSlope (alpha B) 1 =
      12*alpha B*((1:R)^3-alpha B) := divCancel _ _ (by grind)
  grind

theorem posSqBounds {b : R} (hb : 4*b*b = 3) {ν : P R} (hu : unit ν) (p : P R) :
    0 ≤ posSq (dot p ν) ∧ posSq (dot p ν) ≤ norm2 p := by
  have h := (orbitLengths (projectedOrbit hb p hu)).1
  have := squareAlways (dot p ν)
  unfold posSq
  split <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem normOrigin : norm2 (origin : P R) = 0 := by
  change (0:R)*0+0*0=0
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dotOrigin (ν : P R) : dot origin ν = 0 := by
  change (0:R)*ν.1+0*ν.2=0
  grind

theorem unitZ {p : P R} (hp : norm2 p = 1) :
    zterm 3 p = 1 ∧ zterm 6 p = 1 := by
  have h : p ≠ origin := by intro he; rw [he,normOrigin] at hp; grind
  rw [zterm,if_neg h,zterm,if_neg h,hp]
  constructor <;> grind

theorem stressDom {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    dominatesZ B.b (fun p => stress B ν p + zterm 3 p) 14 := by
  refine ⟨by grind,?_⟩
  intro p hp
  dsimp only
  have ⟨h1,h2⟩ := posSqBounds hb.2.1 hu p
  by_cases hn : p = origin
  · subst p
    simp only [stress,dotOrigin,posSq,show ¬(0:R)<0 by grind,if_false,zterm]
    grind
  rw [stress]
  rcases firstOrLarger hb.2.1 hp hn with h|h
  · rw [h,(unitZ h).1]
    rw [h] at h2
    obtain ⟨h3,h4⟩ := unitSlope hb
    have h5 := OrderedRing.mul_le_mul_of_nonneg_right h3 h1
    have h6 := OrderedRing.mul_le_mul_of_nonneg_right h4 h1
    grind
  · obtain ⟨hl,ht⟩ := slopeLimits hb h
    have he := OrderedRing.mul_nonneg hl h1
    have hz := termNonneg 3 p (Or.inl rfl)
    have hm : radialSlope (alpha B) (norm2 p) * norm2 p ≤ 13*zterm 3 p := by
      have hc := cubePos (by grind : 0 < norm2 p)
      apply posCancel hc
      rw [zterm,if_neg hn]
      have := divCancel 1 _ hc
      grind
    have := OrderedRing.mul_le_mul_of_nonneg_left h2 hl
    grind

theorem slopePressure {B : Bulk R} (hb : B.correct) {p : P R} (hp : Lattice B.b p) :
    radialSlope (alpha B) (norm2 p) * norm2 p =
      12*(alpha B*zterm 3 p - (alpha B)^2*zterm 6 p) := by
  by_cases hn : p = origin
  · subst p
    rw [normOrigin,zterm,if_pos rfl,zterm,if_pos rfl]
    grind
  have h := latticeSep hb.2.1 hp (latticeOrigin _) hn
  rw [distZero] at h
  let n := norm2 p
  have h0 : 0 < n := by unfold n; grind
  have h1 := cubePos h0
  have h2 : 0 < n^6 := by have := OrderedRing.mul_pos h1 h1; grind
  have h3 : 0 < n^7 := by have := OrderedRing.mul_pos h2 h0; grind
  rw [zterm,if_neg hn,zterm,if_neg hn]
  change radialSlope (alpha B) n * n = 12*(alpha B*(1/n^3) - (alpha B)^2*(1/n^6))
  apply cancelEq h2
  have ht : n^7 * radialSlope (alpha B) n = 12*alpha B*(n^3-alpha B) := divCancel _ _ h3
  have h4 := congrArg (fun u : R => u*(alpha B)*n^3) (divCancel 1 _ h1)
  have h5 := congrArg (fun u : R => u*(alpha B)^2) (divCancel 1 _ h2)
  grind

theorem stressIdentity {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {p : P R} (hp : Lattice B.b p) :
    cycleSum B.b (fun x => stress B ν x + zterm 3 x) p =
      18*(alpha B*zterm 3 p - (alpha B)^2*zterm 6 p) + 6*zterm 3 p := by
  have h1 : norm2 (spin B.b p) = norm2 p := spinDot hb.2.1 p p
  have h2 : dot (csub (spin B.b p) p) ν = dot (spin B.b p) ν - dot p ν := by
    simp only [dot,csub]; grind
  have h3 : ∀ y : P R, zterm 3 (opp y) = zterm 3 y := by
    intro y
    rw [← spinThree hb.2.1 y,spunZ hb.2.1,spunZ hb.2.1,spunZ hb.2.1]
  have h4 : zterm 3 (csub (spin B.b p) p) = zterm 3 p := by
    rw [← spinSecond hb.2.1,spunZ hb.2.1,spunZ hb.2.1]
  have h5 := (orbitSquares (projectedOrbit hb.2.1 p hu)).1
  have ht := slopePressure hb hp
  let a := radialSlope (alpha B) (norm2 p)
  have h6 := congrArg (fun u => a*u) (positiveSplit (dot p ν))
  have h7 := congrArg (fun u => a*u) (positiveSplit (dot (spin B.b p) ν))
  have h8 := congrArg (fun u => a*u) (positiveSplit (dot (spin B.b p) ν - dot p ν))
  have h9 := congrArg (fun u => a*u) h5
  simp only [cycleSum,stress,oppNorm,oppDot,normThird hb.2.1,h1,h2,h3,h4,spunZ hb.2.1]
  unfold a at h6 h7 h8 h9
  grind

theorem boxEqLimit {b : R} {f g : P R → R} {u v : R} (hf : limit (boxSum b f) u)
    (hg : limit (boxSum b g) v) (h : ∀ p, Lattice b p → f p = g p) : u = v := by
  have h1 := boxOrder hf hg (fun p hp => by rw [h p hp]; exact le_refl _)
  have h2 := boxOrder hg hf (fun p hp => by rw [h p hp]; exact le_refl _)
  grind

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem boxReplace {b : R} {f g : P R → R} {u : R} (hf : limit (boxSum b f) u)
    (h : ∀ p, Lattice b p → f p = g p) : limit (boxSum b g) u := by
  have he : boxSum b f = boxSum b g := by
    funext k
    exact vsumCongr _ (fun p hp => h _ (boxLattice _ _ p hp))
  rwa [← he]

theorem normalStressZero {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    limit (boxSum B.b (stress B ν)) 0 := by
  have h := stressDom hb hu
  obtain ⟨v,hv⟩ := latticeSumExists hr hb h
  have hg := cycleLimit hr hb h hv
  have h3 : limit (boxSum B.b (zterm 3)) B.z6 := hb.2.2.2.2.1
  have h6 : limit (boxSum B.b (zterm 6)) B.z12 := hb.2.2.2.2.2
  have hk := boxAdd (boxTimes (boxSub (boxTimes h3 (alpha B)) (boxTimes h6 ((alpha B)^2))) 18)
    (boxTimes h3 6)
  have he := boxEqLimit hg hk (fun _ hp => stressIdentity hb hu hp)
  have ha : B.z12*alpha B = B.z6 := divCancel _ _ hb.2.2.2.1
  have ht := congrArg (fun z => alpha B * z) ha
  have hv' : v - B.z6 = 0 := by grind
  have hlim := boxSub hv h3
  rw [hv'] at hlim
  apply boxReplace hlim
  intro p _
  dsimp only
  grind

theorem layerLinearTerm {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (boxSum B.b (fun p => stress B ν p - layerTerm B ν p)) v ∧
      10000000000*v ≤ -3514619347 := by
  obtain ⟨g,hg,h1,_⟩ := appendixE4a hr hb hu
  have hh : limit (boxSum B.b (layerTerm B ν)) g := hg
  exact ⟨_,boxSub (normalStressZero hr hb hu) hh,by grind⟩

end
end PlanarLJ.Analysis
