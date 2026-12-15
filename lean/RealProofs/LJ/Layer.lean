import LJ.Orbit
/-! Nine shells in Appendix E.2. All coefficients are integer bounds
with the rounding direction verified in the field. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


/-- V'(sqrt n)/sqrt n in squared-distance coordinates. -/
def radialSlope (a n : R) := 12*a*(n^3-a)/n^7

theorem slopeBound {B : Bulk R} (hb : B.correct) {n : R} (hn : 2 ≤ n) :
    12*106091*(1000*n^3-1061) ≤ 100000000*n^7 * radialSlope (alpha B) n := by
  obtain ⟨ha,hb'⟩ := strictRatio hb
  have h0 : 0 < n := by grind
  have h1 := cubePos h0
  have h2 : 0 < n^7 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos h1 h1) h0
    grind
  have h3 := cubeMono (by grind : (0:R) ≤ 2) hn
  have h4 := OrderedRing.mul_nonneg (by grind : 0 ≤ 100000*alpha B-106091)
    (by grind : 0 ≤ 1000*n^3-1000*alpha B)
  have h5 : n^7*radialSlope (alpha B) n = 12*alpha B*(n^3-alpha B) := divCancel _ _ h2
  grind

theorem gainPerOrbit {B : Bulk R} (hb : B.correct) {n u a x y : R} (hn : 2 ≤ n)
    (ho : orbitEq x y n)
    (hU : 0 ≤ u) (hU' : 100000000^2*n ≤ u*u)
    (hs : 0 ≤ 3*n*100000000-4*u)
    (ht : a*(2*100000000)*(100000000*n^7) ≤
      10000000000*(12*106091*(1000*n^3-1061))*(3*n*100000000-4*u)) :
    a ≤ 10000000000*(radialSlope (alpha B) n * lostSix x y) := by
  let r := u/100000000
  have he : 100000000*r=u := divCancel _ _ (by grind)
  have hr : 0 ≤ r := by grind
  have hn' : n ≤ r*r := by
    have := congrArg (fun z : R => z*z) he
    grind
  have hg := sixProjectionGain ho hr hn'
  have h1 := slopeBound hb hn
  have h2 := cubeMono (by grind : (0:R) ≤ 2) hn
  have h3 : 0 ≤ 12*106091*(1000*n^3-1061) := by grind
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left
    (by grind : 3*n*100000000-4*u ≤ 2*100000000*lostSix x y) h3
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right h1
    (by grind : 0 ≤ 2*100000000*lostSix x y)
  have h0 : 0 < n := by grind
  have h6 := cubePos h0
  have h7 : 0 < n^7 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos h6 h6) h0
    grind
  apply posCancel h7
  grind

def layerTerm (B : Bulk R) (ν p : P R) :=
  radialSlope (alpha B) (norm2 p) * lostProjection (dot p ν)

def coordSite (b : R) (v : Int × Int) := latticePoint b (intR v.1) (intR v.2)

def ringSix (v : Int × Int) : List (Int × Int) :=
  let i := v.1
  let j := v.2
  [(i,j), (0-i,0-j), (0-j,i+j), (j,0-(i+j)), (0-(i+j),i), (i+j,0-i)]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intNegR (i : Int) : (intR (0-i):R) = -intR i := by
  rw [intSub]
  have hz : (intR 0:R) = 0 := by rw [intVia 0 0 (by decide)]; grind
  grind

theorem ringVectors {b : R} (hb : 4*b*b = 3) (i j : Int) :
    let p := coordSite b (i,j)
    let q := spin b p
    let z := csub q p
    (ringSix (i,j)).map (coordSite b) = [p,opp p,q,opp q,z,opp z] := by
  have h := congrArg (fun t : R => t*intR j) hb
  simp only [ringSix,List.map_cons,List.map_nil,coordSite,intAdd,intNegR,latticePoint,
    List.cons.injEq,Prod.mk.injEq,opp,spin,csub]
  grind

theorem normThird {b : R} (hb : 4*b*b = 3) (p : P R) :
    norm2 (csub (spin b p) p) = norm2 p := by
  have h1 := congrArg (fun z : R => z*p.1*p.1) hb
  have h2 := congrArg (fun z : R => z*p.2*p.2) hb
  simp only [norm2,dot,spin,csub]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem oppNorm (p : P R) : norm2 (opp p) = norm2 p := by
  simp only [norm2,dot,opp]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem oppDot (p ν : P R) : dot (opp p) ν = -(dot p ν) := by
  simp only [dot,opp]
  grind

theorem sumRing {B : Bulk R} (hb : B.correct) (ν : P R) (i j : Int) :
    let p := coordSite B.b (i,j)
    vsum (ringSix (i,j)) (fun v => layerTerm B ν (coordSite B.b v)) =
      radialSlope (alpha B) (norm2 p) * lostSix (dot p ν) (dot (spin B.b p) ν) := by
  let p := coordSite B.b (i,j)
  have h1 : norm2 (spin B.b p) = norm2 p := spinDot hb.2.1 p p
  have h2 : dot (csub (spin B.b p) p) ν = dot (spin B.b p) ν - dot p ν := by
    simp only [dot,csub]
    grind
  rw [← sumMap (ringSix (i,j)) (coordSite B.b) (layerTerm B ν),ringVectors hb.2.1]
  dsimp only
  simp only [vsum,List.foldr_cons,List.foldr_nil,layerTerm,oppNorm,oppDot,normThird hb.2.1,lostSix]
  grind

theorem ringFloor {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    (i j : Int) (n u a : R) (he : norm2 (coordSite B.b (i,j)) = n)
    (hn : 2 ≤ n) (hU : 0 ≤ u) (hU' : 100000000^2*n ≤ u*u)
    (hs : 0 ≤ 3*n*100000000-4*u)
    (ht : a*(2*100000000)*(100000000*n^7) ≤
      10000000000*(12*106091*(1000*n^3-1061))*(3*n*100000000-4*u)) :
    a ≤ 10000000000 * vsum (ringSix (i,j)) (fun v => layerTerm B ν (coordSite B.b v)) := by
  have hp := projectedOrbit hb.2.1 (coordSite B.b (i,j)) hu
  rw [he] at hp
  rw [sumRing hb,he]
  exact gainPerOrbit hb hn hp hU hU' hs ht

end
end PlanarLJ.Analysis
