import CapFanSweep
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push
open Real Classical

namespace Fan

variable {X : Config ℝ} {E : Pt → Pt → Prop} {a b : Pt}

theorem mem_darts : (a,b) ∈ darts X E ↔ a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ E a b := by
  constructor
  · intro h
    obtain ⟨x,hx,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hb,hh⟩ := List.mem_filter.mp hy
    exact ⟨hx,hb,@of_decide_eq_true _ (Classical.propDecidable _) hh⟩
  rintro ⟨ha,hb,hh⟩
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨hb,@decide_eq_true _ (Classical.propDecidable _) hh⟩,rfl⟩⟩

theorem darts_nodup (hn : X.Nodup) : (darts X E).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => List.Nodup.map (fun _ _ he => (Prod.mk.inj he).2) (hn.filter _),?_⟩
  apply List.Pairwise.imp _ hn
  intro a b h t ht ht'
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨_,_,he⟩ := List.mem_map.mp ht'
  exact h (Prod.mk.inj he).1.symm

end Fan

/-- The two permutations cancel every angular reading. There is
exactly one crossing of the chosen cut, even on a collinear hull. -/
theorem fan_angles {X : Config ℝ} {E : Pt → Pt → Prop} {L : List Sector}
    (hn : X.Nodup) (hf : (L.map Sector.out).Perm (darts X E))
    (hl : (L.map Sector.back).Perm (darts X E))
    (hex : ∀ a ∈ X, ∃ b ∈ X, a ≠ b ∧ E a b)
    (hr : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, E a b → E a c → turn a b c = 0 →
      0 < dot (csub b a) (csub c a) → b = c)
    (hs : ∀ s ∈ L, Clear X E s) : ∀ a ∈ X, vsum L (Sector.weight a) = 2 := by
  intro a ha
  obtain ⟨r,hr',har,er⟩ := hex a ha
  let F := fun t : Pt × Pt => if a = t.1 then Fan.reading a r t.2 / π else 0
  let cut := fun t : Pt × Pt => if t = (a,r) then (2:ℝ) else 0
  have hw (s : Sector) (h : s ∈ L) :
      s.weight a = F s.back - F s.out + cut s.back := by
    obtain ⟨x,y,z,α⟩ := s
    by_cases he : a = x
    · subst x
      have hy : (a,y) ∈ darts X E := hf.mem_iff.mp (List.mem_map.mpr ⟨_,h,rfl⟩)
      have hz : (a,z) ∈ darts X E := hl.mem_iff.mp (List.mem_map.mpr ⟨_,h,rfl⟩)
      obtain ⟨_,hy',hay,ey⟩ := Fan.mem_darts.mp hy
      obtain ⟨_,hz',haz,ez⟩ := Fan.mem_darts.mp hz
      simpa [F,cut,Sector.weight,Sector.back,Sector.out] using
        Fan.clear_sweep (hs _ h) hay haz har hy' hz' hr' ey ez er (hr a ha)
    simp [F,cut,Sector.weight,Sector.back,Sector.out,he,Ne.symm he]
  rw [vsumCongr L hw,sum_add,sumSub,← sumMap L Sector.back F,← sumMap L Sector.out F,
    ← sumMap L Sector.back cut,vsumPerm hl,vsumPerm hf,vsumPerm hl,sub_self,zero_add]
  rw [← list_vsum,← List.sum_toFinset _ (Fan.darts_nodup hn)]
  have hm := Fan.mem_darts.mpr ⟨ha,hr',har,er⟩
  simp [cut,hm]

end PlanarLJ.Cap.Push
