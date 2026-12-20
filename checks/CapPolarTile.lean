import CapPolarBudget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count.Polar
open Push Real Classical

variable {X : Config ℝ} {a b c n : Pt} {s : Sector} {M : Mesh} {α : ℝ}

def triangle (t : Triple) := Tile.triangle t.1 t.2.1 t.2.2

theorem triangle_inj : Function.Injective triangle := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  simpa [triangle] using h

def gain (f : Sector → ℝ) (t : Triple) := vsum (triangle t).sectors f

def rest (M : Mesh) (X : Config ℝ) :=
  (M.tiles.toFinset \ (triples X).image triangle).toList.flatMap Tile.sectors

theorem rest_sweeps (hm : M.Valid X) (hp : M.Pointed X) (hs : s ∈ rest M X) :
    Sweeps s := by
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hs
  exact sector_sweeps hm hp (List.mem_flatMap.mpr
    ⟨t,List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp ht)).1,h⟩)

/-- Split the entire list of sectors into those of the good faces and
the unused sectors. This uses neither an ordering nor a genericity hypothesis. -/
theorem decompose (hm : M.Valid X) (hp : M.Pointed X) (hs : Loose X)
    (hx : X.Nodup) (f : Sector → ℝ) :
    vsum (rest M X) f + (∑ t ∈ triples X, gain f t) = vsum M.sectors f := by
  have hsub : (triples X).image triangle ⊆ M.tiles.toFinset := by
    intro u hu
    obtain ⟨⟨a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp hu
    exact List.mem_toFinset.mpr (hm.contains hs hp ht)
  have he := Finset.sum_sdiff hsub (f := fun u => (u.sectors.map f).sum)
  rw [Finset.sum_image triangle_inj.injOn] at he
  rw [rest,Mesh.sectors,← list_vsum,← list_vsum,map_flat_sum,map_flat_sum,
    ← List.sum_toFinset _ (hm.nodup hx),← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  simp only [gain,← list_vsum]
  exact he

theorem remaining (hm : M.Valid X) (hp : M.Pointed X)
    (a : Pt) (P : Pt → ℝ) (hn : unit n) :
    0 ≤ vsum (rest M X) (budget X a n) ∧
    (vsum (rest M X) (Sector.weight a) = 0 → vsum (rest M X) (slope a P) = 0) := by
  suffices ∀ L : List Sector, (∀ u ∈ L, Sweeps u) →
      0 ≤ vsum L (budget X a n) ∧ 0 ≤ vsum L (Sector.weight a) ∧
      (vsum L (Sector.weight a) = 0 → vsum L (slope a P) = 0) by
    have he := this (rest M X) (fun _ hu => rest_sweeps hm hp hu)
    exact ⟨he.1,he.2.2⟩
  intro L h
  induction L with
  | nil => exact ⟨le_rfl,le_rfl,fun _ => rfl⟩
  | cons u L ih =>
    have hu := h u List.mem_cons_self
    obtain ⟨hb,hw,he⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨add_nonneg (budget_nonneg X a hn hu) hb,?_⟩
    simp only [vsum,List.foldr_cons,Sector.weight,slope]
    by_cases hax : a = u.x
    · rw [if_pos hax]
      exact ⟨add_nonneg hu.2.2.1.le hw,fun hh => False.elim ((add_pos_of_pos_of_nonneg
        hu.2.2.1 hw).ne' hh)⟩
    rw [if_neg hax,if_neg hax,zero_add,zero_add]
    exact ⟨hw,he⟩

theorem weight_eq (a : Pt) (t : Triple) : gain (Sector.weight a) t = angleAt a t := by
  simp only [gain,triangle,Tile.sectors,vsum,List.foldr_cons,List.foldr_nil,Sector.weight,angleAt]
  ring

theorem face_budget (hx : Loose X) (a : Pt) (hn : unit n)
    {t : Triple} (ht : t ∈ triples X) :
    gain (slope a (project a n)) t ≤ gain (budget X a n) t := by
  have h {x y z : Pt} (hg : GoodTriple X x y z) :
      slope a (project a n) ⟨x,y,z,ratio x y z⟩ ≤ budget X a n ⟨x,y,z,ratio x y z⟩ := by
    obtain ⟨_,hi,hj,hl,hb,_,hc⟩ := hg
    apply budget_bond hx a hn (triangle_sweep hl) hi hj hb
    change bond x z
    unfold bond
    rw [distSymm]
    exact hc
  have hg := (mem_triples.mp ht).1
  exact add_le_add (h hg) (add_le_add (h (goodCyc hg))
    (add_le_add (h (goodCyc (goodCyc hg))) le_rfl))

theorem local_bound (hm : M.Valid X) (hp : M.Pointed X) (hs : Loose X) (hx : X.Nodup)
    (ha : a ∈ X) (hn : unit n) :
    (∑ t ∈ triples X, gain (slope a (project a n)) t) ≤
      if Complete X a then 0 else 2 * 1.02 := by
  obtain ⟨h₀,h₁⟩ := remaining hm hp a (project a n) hn
  split
  · rename_i hc
    have he := decompose hm hp hs hx (Sector.weight a)
    simp only [weight_eq,hm.fans.angle a ha,show (∑ t ∈ triples X, angleAt a t) = 2 from hc] at he
    have hd := decompose hm hp hs hx (slope a (project a n))
    rw [h₁ (by linarith only [he]),zero_add,cancel hm] at hd
    exact hd.le
  have he := decompose hm hp hs hx (budget X a n)
  rw [total_budget hm ha] at he
  apply (Finset.sum_le_sum fun _ ht => face_budget hs a hn ht).trans
  linarith only [he,h₀]

end PlanarLJ.Cap.Count.Polar
