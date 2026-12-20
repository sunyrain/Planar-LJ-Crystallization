import CapFan
import CapTriRim
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Triangulation
open Push Classical

variable {X : Config ℝ} {w : Pt → ℝ} {a b c : Pt} {s : Sector} {t : Tile}

/-- The alternatives specify the angle as well as both rays. -/
def Oriented (X : Config ℝ) (w : Pt → ℝ) (s : Sector) : Prop :=
  (Facet X w s.x s.y s.z ∧ s.α = ratio s.x s.y s.z) ∨
  (Outer X w s.x s.y s.z ∧ s.α = 2 - ratio s.x s.y s.z)

theorem Oriented.clear (h : Oriented X w s) : Clear X (Edge X w) s := by
  rcases h with ⟨hf,ha⟩|⟨ho,ha⟩
  · exact .inl ⟨hf.ccw,ha,fun _ _ hd => hf.vacant hd⟩
  exact .inr ⟨ha,ho.free,ho.alone⟩

theorem Oriented.first (h : Oriented X w s) : Edge X w s.x s.y := by
  rcases h with ⟨hf,_⟩|⟨ho,_⟩
  · exact hf.edge
  exact ho.first

theorem Oriented.last (h : Oriented X w s) : Edge X w s.x s.z := by
  rcases h with ⟨hf,_⟩|⟨ho,_⟩
  · exact hf.rot.rot.edge.symm
  exact ho.last

theorem Oriented.side (h : Oriented X w s) : Facet X w s.x s.y s.z ∨ Outer X w s.x s.y s.z :=
  h.imp And.left And.left

theorem Oriented.angle (h : Oriented X w s) :
    s.α = if leftOf s.x s.y s.z then ratio s.x s.y s.z else 2-ratio s.x s.y s.z := by
  rcases h with ⟨hf,ha⟩|⟨ho,ha⟩
  · rw [if_pos hf.ccw,ha]
  rw [if_neg (ho.noLeft s.z ho.last.snd),ha]

theorem make_sector (h : Facet X w a b c ∨ Outer X w a b c) :
    ∃ α, Oriented X w ⟨a,b,c,α⟩ := by
  rcases h with hf|ho
  · exact ⟨ratio a b c,.inl ⟨hf,rfl⟩⟩
  exact ⟨2-ratio a b c,.inr ⟨ho,rfl⟩⟩

/-- Record each interior facet exactly once, starting at its least
vertex, and each ordered exterior sector once at its own vertex. -/
def Selected (X : Config ℝ) (w : Pt → ℝ) : Tile → Prop
  | .triangle a b c => Facet X w a b c ∧ lex a b ∧ lex a c
  | .rim a b c => Outer X w a b c

theorem Selected.pointed (h : Selected X w t) : t.Pointed X := by
  cases t with
  | triangle => exact h.2
  | rim => exact Outer.noLeft h

theorem Selected.empty (h : Selected X w t) (H : Regular X w) : t.EmptyCircle X := by
  cases t with
  | triangle => exact h.1.empty H
  | rim => trivial

theorem Selected.oriented (h : Selected X w t) (hs : s ∈ t.sectors) : Oriented X w s := by
  cases t with
  | triangle a b c =>
    simp only [Tile.sectors,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · exact .inl ⟨h.1,rfl⟩
    · exact .inl ⟨h.1.rot,rfl⟩
    exact .inl ⟨h.1.rot.rot,rfl⟩
  | rim =>
    obtain rfl := List.mem_singleton.mp hs
    exact .inr ⟨h,rfl⟩

theorem Selected.nodup (h : Selected X w t) : t.sectors.Nodup := by
  cases t with
  | triangle a b c =>
    have h₁ := leftNeq h.1.ccw
    have h₂ := leftNeq h.1.rot.ccw
    have h₃ := (leftNeq h.1.rot.rot.ccw).symm
    simp [Tile.sectors,h₁,h₂,h₃]
  | rim => simp [Tile.sectors]

end PlanarLJ.Cap.Triangulation
