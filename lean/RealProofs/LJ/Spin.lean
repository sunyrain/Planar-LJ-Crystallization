import LJ.Reduction
/-! Section 5.1: turn by sixty degrees, including the collar and half-open convention. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def spin (b : R) (x : P R) : P R := (x.1/2 - b*x.2, b*x.1 + x.2/2)
def opp (x : P R) : P R := (-x.1,-x.2)

theorem spinDot {b : R} (hb : 4*b*b = 3) (x y : P R) :
    dot (spin b x) (spin b y) = dot x y := by
  have h1 := congrArg (fun z : R => z*x.1*y.1) hb
  have h2 := congrArg (fun z : R => z*x.2*y.2) hb
  simp only [spin,dot]
  grind

theorem spinCross {b : R} (hb : 4*b*b = 3) (x y : P R) :
    cross (spin b x) (spin b y) = cross x y := by
  have h1 := congrArg (fun z : R => z*x.1*y.2) hb
  have h2 := congrArg (fun z : R => z*x.2*y.1) hb
  simp only [spin,cross]
  grind

theorem spinUnit {b : R} (hb : 4*b*b = 3) {x : P R} (hu : unit x) : unit (spin b x) :=
  (spinDot hb x x).trans hu

theorem spinD2 {b : R} (hb : 4*b*b = 3) (x y : P R) :
    d2 (spin b x) (spin b y) = d2 x y := by
  have h : csub (spin b x) (spin b y) = spin b (csub x y) := by
    apply Prod.ext <;> simp only [spin,csub] <;> grind
  rw [d2,h,norm2,spinDot hb]
  rfl

theorem spinThree {b : R} (hb : 4*b*b = 3) (x : P R) :
    spin b (spin b (spin b x)) = opp x := by
  have h1 := congrArg (fun z : R => z*x.1) hb
  have h2 := congrArg (fun z : R => z*x.2) hb
  have h3 := congrArg (fun z : R => z*b*x.1) hb
  have h4 := congrArg (fun z : R => z*b*x.2) hb
  apply Prod.ext <;> simp only [spin,opp] <;> grind

theorem spinOnto {b : R} (hb : 4*b*b = 3) (y : P R) : ∃ x, spin b x = y := by
  refine ⟨spin b (spin b (opp y)),?_⟩
  rw [spinThree hb]
  apply Prod.ext <;> simp only [opp] <;> grind

theorem spinInj {b : R} (hb : 4*b*b = 3) {x y : P R} :
    spin b x = spin b y ↔ x = y := by
  constructor
  · intro h
    have hh := congrArg (fun p => spin b (spin b p)) h
    dsimp only at hh
    rw [spinThree hb,spinThree hb] at hh
    simp only [opp,Prod.mk.injEq] at hh
    apply Prod.ext <;> grind
  · exact fun h => congrArg _ h

theorem spinMem {b : R} (hb : 4*b*b = 3) {X : Config R} {x : P R} :
    spin b x ∈ X.map (spin b) ↔ x ∈ X := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    rw [← (spinInj hb).mp he]
    exact hy
  · exact List.mem_map_of_mem

theorem spinNodup {b : R} (hb : 4*b*b = 3) {X : Config R} (h : X.Nodup) :
    (X.map (spin b)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ h
  intro x y hxy e
  exact hxy ((spinInj hb).mp e)

theorem spinLattice {b : R} (hb : 4*b*b = 3) {x : P R} (hx : latticeMember b x) :
    latticeMember b (spin b x) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨i,j,rfl⟩ := boxLattice b k x hk
  apply latticeToBox
  refine ⟨0-j,i+j,?_⟩
  rw [intSub,intAdd]
  have hz : (intR 0:R) = 0 := by rw [intVia 0 0 (by decide)]; grind
  rw [hz]
  have h := congrArg (fun z : R => z*intR j) hb
  apply Prod.ext <;> simp only [spin,latticePoint] <;> grind

theorem spinLatticeIff {b : R} (hb : 4*b*b = 3) (x : P R) :
    latticeMember b (spin b x) ↔ latticeMember b x := by
  refine ⟨?_,fun h => spinLattice hb h⟩
  intro h
  have hh := spinLattice hb (spinLattice hb (spinLattice hb (spinLattice hb (spinLattice hb h))))
  rw [spinThree hb,spinThree hb] at hh
  have ho : opp (opp x) = x := by apply Prod.ext <;> simp only [opp] <;> grind
  rwa [ho] at hh

theorem spinSquare {b : R} (hb : 4*b*b = 3) (ν : P R) (l : R) (x : P R) :
    inSquare (spin b ν) l (spin b x) ↔ inSquare ν l x := by
  rw [inSquare,spinDot hb,spinCross hb]
  rfl

theorem spinAdmissible {B : Bulk R} (hb : B.correct)
    {root : R → R} {ν : P R} {l : R} {X : Config R} (hx : admissibleCell B root ν l X) :
    admissibleCell B root (spin B.b ν) l (X.map (spin B.b)) := by
  have h := hb.2.1
  have ref : ∀ x, referenceSite B (spin B.b ν) (spin B.b x) ↔ referenceSite B ν x := by
    intro x
    rw [referenceSite,spinLatticeIff h,spinDot h]
    rfl
  refine ⟨spinNodup h hx.1,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
    exact (spinSquare h _ _ _).mpr (hx.2.1 x hx')
  · intro y
    obtain ⟨x,rfl⟩ := spinOnto h y
    rw [spinSquare h,interiorBox,spinDot h,spinCross h,spinMem h,ref]
    exact hx.2.2.1 x
  · intro x y
    obtain ⟨u,rfl⟩ := spinOnto h x
    obtain ⟨v,rfl⟩ := spinOnto h y
    dsimp only
    simp only [spinMem h,ref,spinSquare h,Ne,spinInj h,spinD2 h]
    exact hx.2.2.2 u v

theorem spinPair {B : Bulk R} (hb : B.correct) (x y : P R) :
    pair B (spin B.b x) (spin B.b y) = pair B x y := by
  simp only [pair,spinInj hb.2.1,spinD2 hb.2.1]

end
end PlanarLJ.Analysis
