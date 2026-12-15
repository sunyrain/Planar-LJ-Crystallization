import GlueRows
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


def cellRow (B : Bulk ℝ) (ν : Pt) (l : ℝ) (X : Config ℝ) (k : ℕ) (x : Pt) :=
  (vsum X (pair B x) + outsideSum B ν l x k)/2 - eStar B

def rowDelta (B : Bulk ℝ) (X : Config ℝ) (x : Pt) :=
  vsum X (pair B x)/2 - eStar B

theorem rowDelta_sum (B : Bulk ℝ) (X : Config ℝ) :
    vsum X (rowDelta B X) = energy B X - X.length * eStar B := by
  unfold rowDelta energy
  rw [sumSub,sumConst,natR_real]
  simp only [div_eq_inv_mul,sum_mul]

theorem ext_append {B : Bulk ℝ} {ν : Pt} {l : ℝ} {X Y Z : Config ℝ} {k : ℕ}
    (hc : admissibleCell B Real.sqrt ν l X)
    (hy : Y.Nodup) (hz : Z.Nodup) (h1 : ∀ y ∈ Y, y ∈ X)
    (h2 : ∀ z ∈ Z, z ∈ extSites B ν l k) : (Y ++ Z).Nodup := by
  refine List.nodup_append.mpr ⟨hy,hz,?_⟩
  rintro y hym z hzm rfl
  exact (mem_extSites.mp (h2 _ hzm)).2.2 (hc.2.1 _ (h1 _ hym))

/-- The cost of counting a site twice in the collar is limited by
the tail. This is needed even when the truncated cell row is negative. -/
theorem overlap_cost {B : Bulk ℝ} {ν x : Pt} {l : ℝ} {X : Config ℝ} {m : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m)
    (hc : admissibleCell B Real.sqrt ν l X) (hx : x ∈ X) (hr : rim ν l x) (k : ℕ) :
    0 ≤ cellRow B ν l X k x + 5000/(m:ℝ)^4 := by
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith [hg.mlo])
  obtain ⟨Y,Z,hp,hy,hz⟩ := partition X (fun y => d2 x y ≤ (m:ℝ)*m)
  obtain ⟨sy,sz,hY,_⟩ := sepPart (cellSep hc) hp
  have hn := ext_append hc sy.1 (ext_sep hb ν l k).1 hY (fun _ h => h)
  have hl := lattice_subrow hb (rim_frozen hu hg hc hr hx) hn (by
    intro y hh
    rcases List.mem_append.mp hh with h|h
    · exact referenceLattice ((hc.2.2.1 y (hc.2.1 _ (hY _ h))
        (rim_close hu hg hr (hy _ h))).mp (hY _ h))
    exact boxLattice _ _ _ (mem_extSites.mp h).1)
  have ht := remote_row (x:=x) hb hm sz (fun y h => le_of_not_ge (hz _ h))
  rw [appendSum] at hl
  unfold cellRow
  rw [ext_row,vsumPerm hp,appendSum]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

theorem image_row {B : Bulk ℝ} {ν a d x : Pt} {l r : ℝ} {X Y : Config ℝ} {N : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l r) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) {i : CopyId} (_hi : i ∈ stripIds N) (hx : x ∈ X)
    (hn : Y.Nodup) (hin : ∀ z ∈ Y, place a d i z ∈ copies a d X N)
    (hall : ∀ z ∈ X, z ∈ Y) :
    vsum (copies a d X N).toList (pair B (place a d i x)) ≤ vsum Y (pair B x) := by
  have hM := hn.map (place_inj a d i)
  have he : vsum (Y.map (place a d i)) (pair B (place a d i x)) = vsum Y (pair B x) := by
    rw [sumMap]
    exact vsumCongr _ (fun y _ => place_pair _ _ _ _ x y)
  rw [← he]
  apply trim_negative (Finset.nodup_toList _) hM
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact Finset.mem_toList.mpr (hin z hz)
  intro w hw hnot
  obtain ⟨j,_,y,hy,rfl⟩ := mem_copies.mp (Finset.mem_toList.mp hw)
  have hij : i ≠ j := by
    intro h
    subst j
    exact hnot (List.mem_map.mpr ⟨y,hall _ hy,rfl⟩)
  have hne : place a d i x ≠ place a d j y := fun he =>
    hnot (List.mem_map.mpr ⟨x,hall _ hx,he⟩)
  exact attract_unit hb (between_copies hb hu hg hs hc hij hx hy hne)

/-- No control of the exterior is needed at an end or in a corner. -/
theorem row_crude {B : Bulk ℝ} {ν a d x : Pt} {l r : ℝ} {X : Config ℝ} {N : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l r) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) {i : CopyId} (hi : i ∈ stripIds N)
    (hx : x ∈ X) (k : ℕ) :
    rowDelta B (copies a d X N).toList (place a d i x) ≤ cellRow B ν l X k x + 23 := by
  have hh := image_row hb hu hg hs hc hi hx hc.1 (fun _ h => copy_in hi h) (fun _ h => h)
  unfold rowDelta cellRow
  linarith only [hh,outsideLower hb ν l x k,alphaTwo hb]

theorem row_fine {B : Bulk ℝ} {ν a d x : Pt} {l : ℝ} {X : Config ℝ} {N m : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) {i : CopyId} (hi : central N i)
    (hx : x ∈ X) (hgood : ¬corner ν l m x) (k : ℕ) :
    rowDelta B (copies a d X N).toList (place a d i x) ≤ cellRow B ν l X k x + 5000/(m:ℝ)^4 := by
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith [hg.mlo])
  have hi' : i ∈ stripIds N := mem_stripIds.mpr ⟨hi.1.le,hi.2.le⟩
  obtain ⟨Y,Z,hp,hy,hz⟩ := partition (extSites B ν l k) (fun z => d2 x z ≤ (m:ℝ)*m)
  obtain ⟨sy,sz,hY,_⟩ := sepPart (ext_sep hb ν l k) hp
  have hn := ext_append hc hc.1 sy.1 (fun _ h => h) hY
  have hh := image_row hb hu hg hs hc hi' hx hn (by
    intro z hz'
    rcases List.mem_append.mp hz' with h|h
    · exact copy_in hi' h
    have h' := mem_extSites.mp (hY _ h)
    exact exterior_covered hi hu hg hs hc hx hgood (boxLattice _ _ _ h'.1) h'.2 (hy _ h))
    (fun _ h => List.mem_append.mpr (Or.inl h))
  have ht := remote_row (x:=x) hb hm sz (fun y h => le_of_not_ge (hz _ h))
  rw [appendSum] at hh
  unfold rowDelta cellRow
  rw [ext_row,vsumPerm hp,appendSum]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

end PlanarLJ.RealCheck
