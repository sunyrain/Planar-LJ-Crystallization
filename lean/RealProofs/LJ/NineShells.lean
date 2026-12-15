import LJ.Layer
/-! A lower bound on the actual 78 displacements from the listed orbits.
Each representative is an integer coordinate pair on the triangular lattice. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def nineReps : List (Int × Int) :=
  [(1,1),(2,0),(1,2),(2,1),(3,0),(2,2),(1,3),(3,1),(4,0),(2,3),(3,2),(1,4),(4,1)]
def nineSites := nineReps.flatMap ringSix

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem distinctSites : nineSites.Nodup ∧ nineSites.length = 78 := by decide +kernel

theorem coordInject {b : R} (hb : 0 < b) {x y : Int × Int}
    (he : coordSite b x = coordSite b y) : x = y := by
  have inj : ∀ i j : Int, (intR i:R) = intR j → i = j := by
    intro i j h
    by_cases hi : i < j
    · have := intStrict (R := R) hi; grind
    by_cases hj : j < i
    · have := intStrict (R := R) hj; grind
    omega
  have ⟨hx,hy⟩ := latticeInj hb he
  exact Prod.ext (inj _ _ hx) (inj _ _ hy)

theorem nineUnique {b : R} (hb : 0 < b) : (nineSites.map (coordSite b)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ distinctSites.1
  intro a b hab h
  exact hab (coordInject hb h)

set_option maxHeartbeats 4000000 in
theorem nineShells {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    3514619347 ≤ 10000000000 * vsum (nineSites.map (coordSite B.b)) (layerTerm B ν) := by
  have z0 : (intR 0:R) = 0 := by rw [intVia 0 0 (by decide)]; grind
  have z1 : (intR 1:R) = 1 := by change (0:R)+1-0=1; grind
  have z2 : (intR 2:R) = 2 := by change (0:R)+1+1-0=2; grind
  have z3 : (intR 3:R) = 3 := intThree
  have z4 : (intR 4:R) = 4 := intFour
  have h11 := ringFloor hb hu 1 1 3 173205081 1564160769
    (by simp only [coordSite,triMetric hb.2.1,z1]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h20 := ringFloor hb hu 2 0 4 200000000 978114470
    (by simp only [coordSite,triMetric hb.2.1,z2,z0]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h12 := ringFloor hb hu 1 2 7 264575132 275317992
    (by simp only [coordSite,triMetric hb.2.1,z1,z2]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h21 := ringFloor hb hu 2 1 7 264575132 275317992
    (by simp only [coordSite,triMetric hb.2.1,z2,z1]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h30 := ringFloor hb hu 3 0 9 300000000 145317686
    (by simp only [coordSite,triMetric hb.2.1,z3,z0]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h22 := ringFloor hb hu 2 2 12 346410162 67933840
    (by simp only [coordSite,triMetric hb.2.1,z2]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h13 := ringFloor hb hu 1 3 13 360555128 54750679
    (by simp only [coordSite,triMetric hb.2.1,z1,z3]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h31 := ringFloor hb hu 3 1 13 360555128 54750679
    (by simp only [coordSite,triMetric hb.2.1,z3,z1]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h40 := ringFloor hb hu 4 0 16 400000000 31073296
    (by simp only [coordSite,triMetric hb.2.1,z4,z0]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h23 := ringFloor hb hu 2 3 19 435889895 19322033
    (by simp only [coordSite,triMetric hb.2.1,z2,z3]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h32 := ringFloor hb hu 3 2 19 435889895 19322033
    (by simp only [coordSite,triMetric hb.2.1,z3,z2]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h14 := ringFloor hb hu 1 4 21 458257570 14618939
    (by simp only [coordSite,triMetric hb.2.1,z1,z4]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have h41 := ringFloor hb hu 4 1 21 458257570 14618939
    (by simp only [coordSite,triMetric hb.2.1,z4,z1]; grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [sumMap,nineSites,sumFlat]
  let f := fun v => vsum (ringSix v) (fun z => layerTerm B ν (coordSite B.b z))
  change 3514619347 ≤ 10000000000 * vsum nineReps f
  have hc : ∀ (x : Int × Int) (xs : List (Int × Int)),
      vsum (x::xs) f = f x + vsum xs f := fun _ _ => rfl
  have hn : vsum [] f = 0 := rfl
  simp only [nineReps,hc,hn]
  grind

end
end PlanarLJ.Analysis
