import CapWindowStar
import CapFanFamily
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Window

open Push Classical
variable {X : Config ℝ} {M : Mesh} {B : Bulk ℝ} {J : KernelData B} {a b c : Pt}
  {δ L e : ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer}

/-- Sum before any transport. Large triangles are charged once,
even if the short-side graph on them is disconnected. -/
def payment (t : Tile) := (t.pieces.map Piece.mass).sum

def threshold (δ : ℝ) := min (1/200) (18*δ^2)

theorem threshold_pos (hd : 0 < δ) : 0 < threshold δ := by
  unfold threshold
  positivity

theorem payment_sum (H : M.Valid X) (hb : B.correct) (hm : Margin J)
    (hn : X.Nodup) (hs : Loose X) :
    (M.tiles.map payment).sum ≤ delta B X := by
  have he : (M.tiles.map payment).sum = ∑ i, ((M.draw X).part i).mass := by
    change (M.tiles.map payment).sum = ∑ i, (M.pieces.get i).mass
    rw [show (∑ i, (M.pieces.get i).mass) = (M.pieces.map Piece.mass).sum from
      Fin.sum_univ_fun_getElem _ _,Mesh.pieces,map_flat_sum]
    rfl
  rw [he]
  exact Drawing.total_le (H.drawing hn hs) hb hm hn hs

theorem payment_nonneg {t : Tile} (h : t.EmptyCircle X) : 0 ≤ payment t := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  exact Piece.mass_nonneg (Tile.shape h hg)

private theorem triangle_mass (h : Delaunay X a b c) :
    payment (.triangle a b c) = (toll a b+toll b c+toll c a)/2 := by
  have hk : Truncated (fun x y => correction (d2 x y)/4*(1:ℝ)) :=
    truncated_of_cut (by
      intro x y he
      simp only [correction,if_neg he.not_gt,zero_div,zero_mul])
  exact ((split_sound h).tally (fun _ => 3*Dcost/2*1) _ hk).trans
    (Piece.face_mass (ratio_sum h.ccw))

private theorem small_toll (h : 0 < len a b) (ht : toll a b < 1/100) : bond a b := by
  by_contra hn
  linarith only [ht,toll_bad h hn,PlanarLJ.LocalEnergy.constants.1]

private theorem small_face (h : Delaunay X a b c)
    (ht : payment (.triangle a b c) < threshold δ) :
    GoodTriple X a b c ∧ strain (a,b,c) ≤ δ^2 := by
  rw [triangle_mass h] at ht
  have hl := lt_of_lt_of_le ht (min_le_left _ _)
  have h₁ := toll_nonneg a b
  have h₂ := toll_nonneg b c
  have h₃ := toll_nonneg c a
  have ha : bond a b := small_toll (Real.sqrt_pos.mpr (squarePos a b (leftNeq h.ccw)))
    (by linarith only [hl,h₂,h₃])
  have hb : bond b c := small_toll (Real.sqrt_pos.mpr (squarePos b c (leftNeq (leftCyc h.ccw))))
    (by linarith only [hl,h₁,h₃])
  have hc : bond c a := small_toll
    (Real.sqrt_pos.mpr (squarePos c a (leftNeq (leftCyc (leftCyc h.ccw)))))
    (by linarith only [hl,h₁,h₂])
  refine ⟨⟨h.first,h.second,h.third,h.ccw,ha,hb,hc⟩,?_⟩
  have hu := lt_of_lt_of_le ht (min_le_right _ _)
  rw [good_toll ha,good_toll hb,good_toll hc] at hu
  simp only [strain]
  linarith only [hu]

def reliable (X : Config ℝ) (δ : ℝ) (s : Sector) :=
  GoodTriple X s.x s.y s.z ∧ strain (s.x,s.y,s.z) ≤ δ^2

theorem low_payment {t : Tile} (h : t.EmptyCircle X) (ht : payment t < threshold δ)
    (s : Sector) (hs : s ∈ t.sectors) : reliable X δ s := by
  cases t with
  | triangle a b c =>
    have h₀ : Delaunay X a b c := h
    obtain ⟨hg,he⟩ := small_face h₀ ht
    obtain ⟨ha,hb,hc,ho,h₁,h₂,h₃⟩ := hg
    simp only [Tile.sectors,List.mem_cons,List.not_mem_nil,or_false] at hs
    simp only [strain] at he
    rcases hs with rfl|rfl|rfl
    · exact ⟨⟨ha,hb,hc,ho,h₁,h₂,h₃⟩,he⟩
    · refine ⟨⟨hb,hc,ha,leftCyc ho,h₂,h₃,h₁⟩,?_⟩
      simp only [strain]
      linarith only [he]
    refine ⟨⟨hc,ha,hb,leftCyc (leftCyc ho),h₃,h₁,h₂⟩,?_⟩
    simp only [strain]
    linarith only [he]
  | rim a b c =>
    have hu := lt_of_lt_of_le ht (min_le_left _ _)
    simp only [payment,Tile.pieces,List.map_singleton,List.sum_singleton,Push.outer] at hu
    have hm := Piece.hull_mass (a:=a) (b:=b) (c:=c) (α:=2-ratio a b c) (shape_outer a b c)
    have hh : (Dcost:ℝ) = 445/1000 := rfl
    linarith only [hm,hu,toll_nonneg a b,toll_nonneg c a,hh]

end Window

end PlanarLJ.Cap
