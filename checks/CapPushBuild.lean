import CapPushMesh
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

/-- The hull order at a is b,a,c counterclockwise. Thus the ray from
a to b starts the exterior sector, and the ray to c ends it. -/
inductive Tile where
  | triangle (a b c : Pt)
  | rim (a b c : Pt)

def OddRule (f : Pt → Pt → ℂ) := ∀ a b, f b a = -f a b

namespace Tile

def pieces : Tile → List Piece
  | triangle a b c => splitFace a b c
  | rim a b c => [outer a b c]

def sectors : Tile → List Sector
  | triangle a b c =>
    [⟨a,b,c,ratio a b c⟩,⟨b,c,a,ratio b c a⟩,⟨c,a,b,ratio c a b⟩]
  | rim a b c => [⟨a,b,c,2-ratio a b c⟩]

def EmptyCircle (X : Config ℝ) : Tile → Prop
  | triangle a b c => Delaunay X a b c
  | rim _ _ _ => True

variable {X : Config ℝ} {t : Tile} {g : Piece}

theorem shape (h : t.EmptyCircle X) (hg : g ∈ t.pieces) : g.Shape := by
  cases t with
  | triangle a b c => exact (split_sound h).shape _ hg
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp hg
    exact shape_outer _ _ _

theorem mesh (h : t.EmptyCircle X) (hg : g ∈ t.pieces)
    (hs : ∀ s ∈ t.sectors, s.x ∈ X ∧ s.y ∈ X ∧ s.z ∈ X) : g.OnMesh X := by
  cases t with
  | triangle a b c => exact (split_sound h).mesh _ hg
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp hg
    exact hs _ List.mem_cons_self

theorem tally (h : t.EmptyCircle X) (d : Pt → ℝ) {k : Pt → Pt → ℝ} (hk : Truncated k) :
    (t.pieces.map (Piece.tally d k)).sum = (t.sectors.map (Sector.tally d k)).sum := by
  cases t with
  | triangle a b c =>
    rw [pieces,(split_sound h).tally d k hk]
    simp only [whole,sectors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Piece.tally,Sector.tally]
    ring
  | rim a b c =>
    simp only [pieces,outer,sectors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Piece.tally,Sector.tally]
    ring

theorem current (h : t.EmptyCircle X) {f : Pt → Pt → ℂ} (hf : Truncated f) (ho : OddRule f) :
    (t.pieces.map (Piece.current f)).sum = (t.sectors.map (Sector.current f)).sum := by
  cases t with
  | triangle a b c =>
    rw [pieces,(split_sound h).current f hf]
    simp only [sectors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Sector.current,
      ho a b,ho b c,ho c a]
    ring
  | rim a b c =>
    simp only [pieces,outer,sectors,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Piece.current,Sector.current,ho c a]
    ring

end Tile

/-- The input is a list of ordinary triangles and one exterior sector
per hull vertex. The count test is on the unsplit list. -/
structure Mesh where
  E : Pt → Pt → Prop
  tiles : List Tile

namespace Mesh

def sectors (M : Mesh) := M.tiles.flatMap Tile.sectors
def pieces (M : Mesh) := M.tiles.flatMap Tile.pieces
def draw (M : Mesh) (X : Config ℝ) := Drawing.ofMesh X M.E M.pieces.get

structure Valid (M : Mesh) (X : Config ℝ) : Prop where
  extend : Extends X M.E
  triangles : ∀ t ∈ M.tiles, t.EmptyCircle X
  fans : Fans X M.E M.sectors

variable {M : Mesh} {X : Config ℝ}

theorem Valid.shapes (H : M.Valid X) {g : Piece} (hg : g ∈ M.pieces) :
    g.Shape ∧ g.OnMesh X := by
  obtain ⟨t,ht,hg'⟩ := List.mem_flatMap.mp hg
  have h := H.triangles t ht
  exact ⟨Tile.shape h hg',Tile.mesh h hg'
    (fun _ hs => H.fans.sites (List.mem_flatMap.mpr ⟨t,ht,hs⟩))⟩

theorem Valid.counts (H : M.Valid X) (hn : X.Nodup) : (M.draw X).Counts X := by
  intro d k hk
  change (∑ i, (M.pieces.get i).tally d k) =
    2*vsum X (fun a => d a + vsum X (fun b => ind (a ≠ b ∧ M.E a b)*k a b))
  rw [show (∑ i, (M.pieces.get i).tally d k) = (M.pieces.map (Piece.tally d k)).sum
    from Fin.sum_univ_fun_getElem _ _,← H.fans.tally hn d k,pieces,sectors,map_flat_sum,map_flat_sum]
  exact congrArg List.sum (List.map_congr_left (fun t ht => Tile.tally (H.triangles t ht) d
    (truncated_of_cut hk)))

/-- The graph price and pointwise bounds are automatic for any mesh
meeting these finite geometric conditions. -/
theorem Valid.drawing (H : M.Valid X) (hn : X.Nodup) (hs : Loose X) : (M.draw X).Valid X :=
  Drawing.valid_of_mesh hs H.extend (fun i => (H.shapes (M.pieces.get_mem i)).2)
    (fun i => (H.shapes (M.pieces.get_mem i)).1) (H.counts hn)

/-- Exact cancellation for every odd truncated rule, including the
product with any symmetric average of a vector test on an edge. -/
theorem Valid.closed (H : M.Valid X) {f : Pt → Pt → ℂ} (hf : Truncated f) (ho : OddRule f) :
    ∑ i, ((M.draw X).part i).current f = 0 := by
  have he : ∑ i, ((M.draw X).part i).current f = (M.pieces.map (Piece.current f)).sum :=
    Fin.sum_univ_fun_getElem M.pieces (Piece.current f)
  rw [he,← H.fans.current f,pieces,sectors,map_flat_sum,map_flat_sum]
  exact congrArg List.sum (List.map_congr_left (fun t ht =>
    Tile.current (H.triangles t ht) hf ho))

end Mesh
end PlanarLJ.Cap.Push
