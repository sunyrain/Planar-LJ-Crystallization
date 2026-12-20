import CapFanMeshList
import CapTriSide
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Triangulation
open Push Classical

variable {X : Config ℝ} {w : Pt → ℝ} {a b c : Pt} {s : Sector} {t : Tile}

private theorem perm_darts (hn : X.Nodup) (dir : Sector → Pt × Pt)
    (he : ∀ s, Oriented X w s → Edge X w (dir s).1 (dir s).2)
    (hi : ∀ s t, Oriented X w s → Oriented X w t → dir s = dir t → s = t)
    (hc : ∀ a b, Edge X w a b → ∃ s, Oriented X w s ∧ dir s = (a,b)) :
    ((mesh X w).sectors.map dir).Perm (darts X (Edge X w)) := by
  have hf := (nodup_sectors X w).map_on (f := dir)
    (fun s hs t ht => hi s t (mem_sector.mp hs) (mem_sector.mp ht))
  apply (List.perm_ext_iff_of_nodup hf (Fan.darts_nodup hn)).mpr
  rintro ⟨a,b⟩
  rw [List.mem_map,Fan.mem_darts]
  constructor
  · rintro ⟨s,hs,hs'⟩
    have h := he s (mem_sector.mp hs)
    rw [hs'] at h
    exact ⟨h.fst,h.snd,h.ne,h⟩
  rintro ⟨_,_,_,h⟩
  obtain ⟨s,hs,h'⟩ := hc a b h
  exact ⟨s,mem_sector.mpr hs,h'⟩

private theorem same_angle {α β : ℝ} (h : Oriented X w ⟨a,b,c,α⟩)
    (h' : Oriented X w ⟨a,b,c,β⟩) : α = β :=
  h.angle.trans h'.angle.symm

theorem front_perm (H : Regular X w) (hn : X.Nodup) :
    ((mesh X w).sectors.map Sector.out).Perm (darts X (Edge X w)) := by
  apply perm_darts hn _ (fun _ h => h.first)
  · rintro ⟨a,b,c,α⟩ ⟨d,e,f,β⟩ h h' he
    change (a,b) = (d,e) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hh : c = f := (front H h.first).unique h.side h'.side
    subst f
    rw [same_angle h h']
  intro a b h
  obtain ⟨c,hc⟩ := (front H h).exists
  obtain ⟨α,hs⟩ := make_sector hc
  exact ⟨_,hs,rfl⟩

theorem back_perm (H : Regular X w) (hn : X.Nodup) :
    ((mesh X w).sectors.map Sector.back).Perm (darts X (Edge X w)) := by
  apply perm_darts hn _ (fun _ h => h.last)
  · rintro ⟨a,b,c,α⟩ ⟨d,e,f,β⟩ h h' he
    change (a,c) = (d,f) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hh : b = e := (back H h.last).unique h.side h'.side
    subst e
    rw [same_angle h h']
  intro a c h
  obtain ⟨b,hb⟩ := (back H h).exists
  obtain ⟨α,hs⟩ := make_sector hb
  exact ⟨_,hs,rfl⟩

theorem mesh_valid (H : Regular X w) (hn : X.Nodup) (hm : 1 < X.length) :
    (mesh X w).Valid X := by
  have hf := front_perm H hn
  have hl := back_perm H hn
  refine ⟨H.extends,fun _ ht => (mem_tileList.mp ht).empty H,hf,hl,?_⟩
  exact fan_angles hn hf hl (H.neighbor hn hm) (fun _ _ _ _ _ _ h h' => H.ray h h')
    (fun _ hs => (mem_sector.mp hs).clear)

theorem mesh_pointed (X : Config ℝ) (w : Pt → ℝ) : (mesh X w).Pointed X :=
  fun _ ht => (mem_tileList.mp ht).pointed

/-- Every finite configuration with at least two distinct sites
admits the required mesh. No generic position is assumed. -/
theorem mesh_exists {X : Config ℝ} (hn : X.Nodup) (hm : 1 < X.length) :
    ∃ M : Mesh, M.Valid X ∧ M.Pointed X := by
  obtain ⟨w,H⟩ := exists_regular X
  exact ⟨mesh X w,mesh_valid H hn hm,mesh_pointed X w⟩

end PlanarLJ.Cap.Triangulation
