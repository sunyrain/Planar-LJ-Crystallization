import CapChargeBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


namespace Charge

variable {X : Config ℝ} {M : Mesh} {x : Pt}

private def part (x : Pt) (g : Piece) := if g.Good then angleAt x g.triple else 0

private theorem tile_credit (hm : M.Valid X) (hp : M.Pointed X) (x : Pt)
    {t : Tile} (ht : t ∈ M.tiles) :
    (t.sectors.map (credit x)).sum = (t.pieces.map (part x)).sum := by
  have h := hm.triangles _ ht
  cases t with
  | rim a b c =>
    have hs : (⟨a,b,c,2-ratio a b c⟩ : Sector) ∈ M.sectors :=
      List.mem_flatMap.mpr ⟨_,ht,List.mem_cons_self⟩
    have hn : ¬leftOf a b c := hp _ ht c (hm.fans.sites hs).2.2
    simp [Tile.pieces,Tile.sectors,Push.outer,part,Piece.Good,credit,sound,hn]
  | triangle a b c =>
    have h₁ : leftOf a b c := (show Delaunay X a b c from h).ccw
    have h₂ := leftCyc h₁
    have h₃ := leftCyc h₂
    by_cases hg : bond a b ∧ bond b c ∧ bond c a
    · have ha : len a b < 21/10 := by linarith only [bond_short hg.1]
      have hb : len b c < 21/10 := by linarith only [bond_short hg.2.1]
      simp [Tile.pieces,Tile.sectors,splitFace,ha,hb,whole,part,Piece.Good,Piece.triple,
        credit,sound,h₁,h₂,h₃,hg.1,hg.2.1,hg.2.2,angleAt,Sector.weight,add_assoc]
    have hn₂ : ¬ (bond b c ∧ bond c a ∧ bond a b) := fun g => hg ⟨g.2.2,g.1,g.2.1⟩
    have hn₃ : ¬ (bond c a ∧ bond a b ∧ bond b c) := fun g => hg ⟨g.2.1,g.2.2,g.1⟩
    have hn : ((Tile.triangle a b c).sectors.map (credit x)).sum = 0 := by
      simp [Tile.sectors,credit,sound,hg,hn₂,hn₃]
    rw [hn,Tile.pieces,splitFace]
    split_ifs <;> simp [joined,alone,whole,part,Piece.Good,hg]

theorem credit_sum (hm : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup) (hs : Loose X)
    (x : Pt) : vsum M.sectors (credit x) = ∑ t ∈ triples X, angleAt x t := by
  rw [← hm.good_sum hn hs hp,Drawing.goodSlots,Finset.sum_filter]
  change vsum M.sectors (credit x) = ∑ i, part x (M.pieces.get i)
  rw [show (∑ i, part x (M.pieces.get i)) = (M.pieces.map (part x)).sum
    from Fin.sum_univ_fun_getElem M.pieces (part x),← list_vsum,
    Mesh.sectors,Mesh.pieces,map_flat_sum,map_flat_sum]
  exact congrArg List.sum (List.map_congr_left fun _ ht => tile_credit hm hp x ht)

theorem credit_le (hm : M.Valid X) (hx : x ∈ X) : vsum M.sectors (credit x) ≤ 2 := by
  rw [← hm.fans.angle x hx]
  exact sumCompare _ _ _ fun s hs => paid s (angles hs).1 x

end Charge

end PlanarLJ.Cap.Count
