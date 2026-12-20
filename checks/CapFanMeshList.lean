import CapFanMeshBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Triangulation
open Push Classical

variable {X : Config ℝ} {w : Pt → ℝ} {a b c : Pt} {s : Sector} {t : Tile}

private theorem lex_not (h : lex a b) : ¬lex b a := by
  unfold lex at *
  grind

theorem least_vertex (h : leftOf a b c) :
    (lex a b ∧ lex a c) ∨ (lex b c ∧ lex b a) ∨ (lex c a ∧ lex c b) := by
  have hab := leftNeq h
  have hbc := leftNeq (leftCyc h)
  have hca := leftNeq (leftCyc (leftCyc h))
  clear h
  unfold lex
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨p,q⟩ := c
  simp only [ne_eq,Prod.mk.injEq] at hab hbc hca
  grind

/-- Recovering the tile from an incident sector rules out all
multiplicities in the expanded list of sectors. -/
private def owner (s : Sector) : Tile :=
  if leftOf s.x s.y s.z then
    if lex s.x s.y ∧ lex s.x s.z then .triangle s.x s.y s.z
    else if lex s.y s.z ∧ lex s.y s.x then .triangle s.y s.z s.x
    else .triangle s.z s.x s.y
  else .rim s.x s.y s.z

private theorem selected_owner (h : Selected X w t) (hs : s ∈ t.sectors) : owner s = t := by
  cases t with
  | triangle a b c =>
    have h₁ := h.1.ccw
    have h₂ := h.1.rot.ccw
    have h₃ := h.1.rot.rot.ccw
    have hab := h.2.1
    have hac := h.2.2
    simp only [Tile.sectors,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · simp [owner,h₁,hab,hac]
    · simp [owner,h₂,lex_not hab,lex_not hac]
    simp [owner,h₃,hab,hac,lex_not hac]
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp hs
    simp [owner,(Outer.noLeft h) c (Outer.last h).snd]

private theorem oriented_tile (h : Oriented X w s) : ∃ t, Selected X w t ∧ s ∈ t.sectors := by
  obtain ⟨a,b,c,α⟩ := s
  simp only [Oriented] at h
  rcases h with ⟨hf,rfl⟩|⟨ho,rfl⟩
  · rcases least_vertex hf.ccw with h|h|h
    · exact ⟨.triangle a b c,⟨hf,h⟩,List.mem_cons_self⟩
    · exact ⟨.triangle b c a,⟨hf.rot,h⟩,by simp [Tile.sectors]⟩
    exact ⟨.triangle c a b,⟨hf.rot.rot,h⟩,by simp [Tile.sectors]⟩
  exact ⟨.rim a b c,ho,List.mem_cons_self⟩

private def pool (X : Config ℝ) : Finset Tile :=
  let T := X.toFinset ×ˢ (X.toFinset ×ˢ X.toFinset)
  T.image (fun t => Tile.triangle t.1 t.2.1 t.2.2) ∪
    T.image (fun t => Tile.rim t.1 t.2.1 t.2.2)

def tileList (X : Config ℝ) (w : Pt → ℝ) := ((pool X).filter (Selected X w)).toList

theorem mem_tileList : t ∈ tileList X w ↔ Selected X w t := by
  rw [tileList,Finset.mem_toList,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  cases t with
  | triangle a b c =>
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(a,b,c),by simp [h.1.fst,h.1.snd,h.1.thd],rfl⟩)
  | rim a b c =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a,b,c),by simp [(Outer.first h).fst,(Outer.first h).snd,(Outer.last h).snd],rfl⟩)

def mesh (X : Config ℝ) (w : Pt → ℝ) : Mesh := ⟨Edge X w,tileList X w⟩

theorem mem_sector : s ∈ (mesh X w).sectors ↔ Oriented X w s := by
  change s ∈ (tileList X w).flatMap Tile.sectors ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t,ht,hs⟩
    exact (mem_tileList.mp ht).oriented hs
  intro h
  obtain ⟨t,ht,hs⟩ := oriented_tile h
  exact ⟨t,mem_tileList.mpr ht,hs⟩

theorem nodup_sectors (X : Config ℝ) (w : Pt → ℝ) : (mesh X w).sectors.Nodup := by
  change ((tileList X w).flatMap Tile.sectors).Nodup
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ ht => (mem_tileList.mp ht).nodup,?_⟩
  have hn : (tileList X w).Nodup := Finset.nodup_toList _
  apply List.Pairwise.imp_of_mem _ hn
  intro t u ht hu hne s hs hs'
  exact hne ((selected_owner (mem_tileList.mp ht) hs).symm.trans
    (selected_owner (mem_tileList.mp hu) hs'))

end PlanarLJ.Cap.Triangulation
