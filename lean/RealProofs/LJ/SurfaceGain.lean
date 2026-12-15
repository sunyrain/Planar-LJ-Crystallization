import LJ.NineShells
/-! Equation (E4a), on the whole lattice. All partial sums use the same
coefficient cutoff as the bulk constants. The summands are nonnegative. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem slopeLimits {B : Bulk R} (hb : B.correct) {n : R} (hn : 2 ≤ n) :
    0 ≤ radialSlope (alpha B) n ∧ n^4*radialSlope (alpha B) n ≤ 13 := by
  have h0 : 0 < n := by grind
  have h1 := cubePos h0
  have h2 : 0 < n^7 := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos h1 h1) h0
    grind
  have h3 := cubeMono (by grind : (0:R) ≤ 2) hn
  have h4 := slopeBound hb hn
  have h5 : n^7*radialSlope (alpha B) n = 12*alpha B*(n^3-alpha B) := divCancel _ _ h2
  have h6 := (strictRatio hb).2
  have h7 := OrderedRing.mul_nonneg (Preorder.le_of_lt h1) (by grind : 0 ≤ 13-12*alpha B)
  have h8 := squareAlways (alpha B)
  constructor
  · apply posCancel h2; grind
  · apply posCancel h1; grind

theorem layerBounds {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {p : P R} (hp : Lattice B.b p) :
    0 ≤ layerTerm B ν p ∧ layerTerm B ν p ≤ 13*zterm 3 p := by
  by_cases h : 1 < dot p ν
  · have h1 := (orbitLengths (projectedOrbit hb.2.1 p hu)).1
    have h2 := OrderedRing.mul_pos (by grind : 0 < dot p ν) (by grind : 0 < dot p ν-1)
    have h3 : 1 < norm2 p := by grind
    obtain ⟨m,hm⟩ := latticeInt hb.2.1 hp
    have hi : 2 ≤ m := by
      by_cases h' : m ≤ 1
      · have hk := intSmallLe (R := R) h'
        have hj : (intR 1:R) = 1 := by change (0:R)+1-0=1; grind
        grind
      · omega
    have h4 := intSmallLe (R := R) hi
    have h5 : (intR 2:R) = 2 := by change (0:R)+1+1-0=2; grind
    have h6 : 2 ≤ norm2 p := by grind
    obtain ⟨ha,hu'⟩ := slopeLimits hb h6
    have hn : p ≠ origin := by
      intro hne
      rw [hne] at h3
      change 1 < (0:R)*0+0*0 at h3
      grind
    rw [layerTerm,lostProjection,if_pos h,zterm,if_neg hn]
    refine ⟨OrderedRing.mul_nonneg ha (Preorder.le_of_lt h2),?_⟩
    apply le_trans (OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : dot p ν * (dot p ν-1) ≤ norm2 p) ha)
    have hc := cubePos (by grind : 0 < norm2 p)
    apply posCancel hc
    have := divCancel 1 _ hc
    grind
  · rw [layerTerm,lostProjection,if_neg h]
    have := termNonneg 3 p (Or.inl rfl)
    grind

def layerPartial (B : Bulk R) (ν : P R) (k : Nat) :=
  vsum (latticeBox B.b k) (layerTerm B ν)

theorem layerLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (layerPartial B ν) v := by
  have h1 : ∀ k, -13*B.z6 ≤ -layerPartial B ν k := by
    intro k
    have ht := sumCompare (latticeBox B.b k) (layerTerm B ν) (fun p => 13*zterm 3 p)
      (fun p hp => (layerBounds hb hu (boxLattice _ _ p hp)).2)
    rw [sum_mul] at ht
    have hz := (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 k).1
    change vsum _ _ ≤ 13*Zsum B.b 3 k at ht
    unfold layerPartial
    grind
  have h2 : ∀ k, 0 ≤ k → -layerPartial B ν (k+1) ≤ -layerPartial B ν k := by
    intro k _
    have ht := sumCompare (shell B.b k) (fun _ => 0) (layerTerm B ν)
      (fun p hp => (layerBounds hb hu (shellLattice _ _ hp)).1)
    rw [sum_zero] at ht
    rw [layerPartial,latticeBox,appendSum,layerPartial]
    grind
  obtain ⟨v,hv⟩ := decreasingLimit hr (fun k => -layerPartial B ν k) _ h1 0 h2
  refine ⟨-v,?_⟩
  intro d hd
  obtain ⟨N,hN⟩ := hv d hd
  refine ⟨N,?_⟩
  intro n hn
  have := close_upper (hN n hn)
  have := close_lower (hN n hn)
  unfold close modR
  split <;> grind

theorem layerEventually {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    Eventually (fun k => vsum (nineSites.map (coordSite B.b)) (layerTerm B ν) ≤
      layerPartial B ν k) := by
  let Y := nineSites.map (coordSite B.b)
  obtain ⟨m,hm⟩ := finiteCutoff (b := B.b) Y (by
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact latticeToBox ⟨z.1,z.2,rfl⟩)
  refine ⟨m,?_⟩
  intro k hk
  have h := nonposSubset (latticeBox B.b k) Y (fun x => (-1)*layerTerm B ν x)
    (nineUnique hb.1) (hm k hk)
    (fun x hx => by have := (layerBounds hb hu (boxLattice _ _ x hx)).1; grind)
  rw [sum_mul,sum_mul] at h
  change vsum Y _ ≤ vsum (latticeBox B.b k) _
  grind

theorem appendixE4a {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (layerPartial B ν) v ∧ 3514619347 ≤ 10000000000*v ∧ 35144 < 100000*v := by
  obtain ⟨v,hv⟩ := layerLimit hr hb hu
  have h1 := eventualLower hv (layerEventually hb hu)
  have h2 := nineShells hb hu
  exact ⟨v,hv,by grind,by grind⟩

end
end PlanarLJ.Analysis
