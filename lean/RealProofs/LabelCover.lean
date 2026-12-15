import RectFrame
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


def proj (ν : Pt) (t : ℝ) (z : Pt) := sx t (coord ν z)

theorem proj_plane (ν : Pt) (t s : ℝ) : Plane (fun z => proj ν t z-s) :=
  ⟨-ν.2+t*ν.1,ν.1+t*ν.2,-s,by
    intro z
    simp only [proj,sx,coord_apply,dot,perp]
    ring⟩

theorem proj_scale (ν : Pt) (t T : ℝ) (z : Pt) :
    proj ν t (scale T z) = T*proj ν t z := by
  simp only [proj,sx,coord_apply,dot,scale]
  ring

def EdgeHit (X : Config ℝ) (t s : ℝ) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, Out X t a b ∧ sx t a < s ∧ s ≤ sx t b

private theorem tri_sides {ν a b c z : Pt} {t : ℝ} (hl : leftOf a b c)
    (hz : OpenTri a b c z) (hne : proj ν t a ≠ proj ν t b) :
    (proj ν t a < proj ν t z ∨ proj ν t b < proj ν t z ∨ proj ν t c < proj ν t z) ∧
    (proj ν t z ≤ proj ν t a ∨ proj ν t z ≤ proj ν t b ∨ proj ν t z ≤ proj ν t c) := by
  constructor
  · by_contra! hall
    obtain ⟨ha,hb,hc⟩ := hall
    rcases lt_or_eq_of_le ha with h|h
    · have ht := insidePositive hl hz (proj_plane ν t (proj ν t z))
        (sub_pos.mpr h) (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
      linarith
    · have hz' : OpenTri b c a z := ⟨hz.2.1,hz.2.2,hz.1⟩
      have h' := hb.lt_of_ne (h.trans_ne hne)
      have ht := insidePositive (leftCyc hl) hz' (proj_plane ν t (proj ν t z))
        (sub_pos.mpr h') (sub_nonneg.mpr hc) (sub_nonneg.mpr ha)
      linarith
  · by_contra! hall
    obtain ⟨ha,hb,hc⟩ := hall
    have hp : Plane (fun x => proj ν t z-proj ν t x) := by
      obtain ⟨u,v,w,he⟩ := proj_plane ν t (proj ν t z)
      exact ⟨-u,-v,-w,by intro x; linarith only [he x]⟩
    have ht := insidePositive hl hz hp (sub_pos.mpr ha) (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hc.le)
    linarith

private theorem hit_bond {ν a b : Pt} {X : Config ℝ} {t s : ℝ}
    (hu : unit ν) (hs : Sep (855/1000) X) (ha : a ∈ X) (hb : b ∈ X)
    (h : bond a b) (ha' : proj ν t a < s) (hb' : s ≤ proj ν t b) :
    EdgeHit (X.map (coord ν)) t s := by
  have h' : bond (coord ν a) (coord ν b) := by rw [bond,coord_metric hu]; exact h
  have h₁ := List.mem_map_of_mem (f := coord ν) ha
  have h₂ := List.mem_map_of_mem (f := coord ν) hb
  exact ⟨_,h₁,_,h₂,⟨bond_edge (coord_sep hu hs) h₁ h₂ h',ha'.trans_le hb'⟩,ha',hb'⟩

private theorem bond_rev {a b : Pt} (h : bond a b) : bond b a := by
  rw [bond,distSymm]
  exact h

/-- Projection of each labelled point meets a short Gabriel edge. -/
theorem label_hit {ν z : Pt} {X : Config ℝ} {t : ℝ}
    (hu : unit ν) (hs : Sep (855/1000) X) (hg : Generic (X.map (coord ν)) t)
    (hz : label Real.sqrt 1 0 X z ≠ origin) :
    EdgeHit (X.map (coord ν)) t (proj ν t z) := by
  have hw : ∃ w, labelWitness Real.sqrt 1 0 X z w := by
    by_contra hn
    exact hz (by rw [label,dif_neg hn])
  obtain ⟨_,a,ha,b,hb,c,hc,_,_,hl,hab,hbc,hca,h₁,h₂,h₃,_⟩ := hw
  have he (x : Pt) : relocate Real.sqrt 1 0 x = x := by
    ext <;> simp [relocate,csub,scale,natR_real]
  rw [he,he] at h₁ h₂ h₃
  have hne : proj ν t a ≠ proj ν t b := by
    intro h
    apply (bond_edge hs ha hb hab).1
    exact (coord_sq hu).injective (hg _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) h)
  obtain ⟨hlo,hhi⟩ := tri_sides hl ⟨h₁,h₂,h₃⟩ hne
  rcases hlo with h|h|h <;> rcases hhi with h'|h'|h'
  · exact False.elim (h.not_ge h')
  · exact hit_bond hu hs ha hb hab h h'
  · exact hit_bond hu hs ha hc (bond_rev hca) h h'
  · exact hit_bond hu hs hb ha (bond_rev hab) h h'
  · exact False.elim (h.not_ge h')
  · exact hit_bond hu hs hb hc hbc h h'
  · exact hit_bond hu hs hc ha hca h h'
  · exact hit_bond hu hs hc hb (bond_rev hbc) h h'
  · exact False.elim (h.not_ge h')

/-- One strip of width R(1+t) per unoccupied slot, on either side of the sweep. -/
theorem label_cover {ν z : Pt} {X : Config ℝ} {t T : ℝ}
    (hu : unit ν) (hs : Sep (855/1000) X) (hg : Generic (X.map (coord ν)) t)
    (ht : 0 ≤ t) (hT : 0 < T) (u : Bool)
    (hz : label Real.sqrt 1 0 X (scale T z) ≠ origin) :
    ∃ w ∈ freeList (X.map (coord ν)) t u,
      (sx t w - 131/100*(1+t))/T ≤ proj ν t z ∧ proj ν t z ≤ sx t w/T := by
  have h := label_hit hu hs hg hz
  rw [proj_scale] at h
  obtain ⟨w,hw,hv,hh,a,_,b,_,he,ha,hb⟩ := free_slot hg u h
  exact ⟨w,freeList_mem.mpr ⟨hw,hv⟩,
    (div_le_iff₀ hT).mpr (by linarith only [ha,hb,sx_width ht he]),
    (le_div_iff₀ hT).mpr (by linarith only [hh])⟩

end PlanarLJ.RealCheck
