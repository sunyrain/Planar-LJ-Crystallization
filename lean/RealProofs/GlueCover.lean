import GlueRim
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


theorem collar_in {B : Bulk ℝ} {ν w : Pt} {l : ℝ} {X : Config ℝ}
    (hc : admissibleCell B Real.sqrt ν l X) (hw : Lattice B.b w)
    (hn : -l/2 ≤ dot w ν ∧ dot w ν < 0)
    (ht : -l/2 ≤ cross ν w ∧ cross ν w < l/2)
    (hr : dot w ν ≤ -l/2+Real.sqrt l ∨ cross ν w ≤ -l/2+Real.sqrt l ∨
      l/2-Real.sqrt l ≤ cross ν w) : w ∈ X := by
  have h1 : inSquare ν l w := by
    unfold inSquare inInterval
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have h2 : ¬interiorBox Real.sqrt ν l w := by
    simp only [interiorBox,abs_modR]
    intro h
    rcases hr with h'|h'|h'
    · linarith only [h.1,h',neg_le_abs (dot w ν)]
    · linarith only [h.2,h',neg_le_abs (cross ν w)]
    · linarith only [h.2,h',le_abs_self (cross ν w)]
  exact (hc.2.2.1 w h1 h2).mpr ⟨latticeToBox hw,hn.2⟩

/-- Move a site into the horizontal span of a neighboring cell. -/
theorem choose_neighbor {B : Bulk ℝ} {ν a d z : Pt} {l m : ℝ}
    (hg : GlueSize l m) (hs : Stride B ν l a d)
    (ht : -l/2-m ≤ cross ν z ∧ cross ν z ≤ l/2+m) :
    ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧
      (-2 ≤ k*dot a ν ∧ k*dot a ν ≤ 2) ∧
      (-l/2+3 ≤ cross ν z-k*cross ν a ∧ cross ν z-k*cross ν a ≤ l/2-3) ∧
      (¬inInterval l (cross ν z) →
        cross ν z-k*cross ν a ≤ -l/2+Real.sqrt l ∨
        l/2-Real.sqrt l ≤ cross ν z-k*cross ν a) := by
  by_cases h₁ : cross ν z < -l/2+3
  · refine ⟨-1,by decide,?_,?_,?_⟩
    · norm_num
      constructor <;> linarith [hs.an]
    · norm_num
      constructor <;> linarith [hs.ay,hg.long,hg.mlo]
    intro _
    right
    norm_num
    linarith only [hs.ay,hg.collar,ht]
  by_cases h₂ : l/2-3 < cross ν z
  · refine ⟨1,by decide,?_,?_,?_⟩
    · simpa using hs.an
    · norm_num
      constructor <;> linarith [hs.ay,hg.long,hg.mlo]
    intro _
    left
    norm_num
    linarith only [hs.ay,hg.collar,ht]
  refine ⟨0,by decide,by norm_num,?_,?_⟩
  · norm_num
    constructor <;> linarith
  intro h
  exact False.elim (h (by unfold inInterval; constructor <;> linarith))

/-- Outside the two corners near the free boundary, every nearby
reference site is actually present, including at the bottom corners. -/
theorem reference_covered {B : Bulk ℝ} {ν a d z : Pt} {l m : ℝ} {X : Config ℝ}
    {N : ℕ} {i : CopyId} (hi : central N i)
    (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (hz : Lattice B.b z)
    (hn : -l/2-m ≤ dot z ν ∧ dot z ν < -2)
    (ht : -l/2-m ≤ cross ν z ∧ cross ν z ≤ l/2+m)
    (ho : dot z ν ≤ -l/2+3 ∨ ¬ inInterval l (cross ν z)) :
    place a d i z ∈ copies a d X N := by
  obtain ⟨k,hk,hkn,hkt,hkr⟩ := choose_neighbor hg hs ht
  let w := z-k • a
  have hw : Lattice B.b w := latticeDiff hz (lattice_zsmul hs.la k)
  have wn : dot w ν = dot z ν-k*dot a ν := by simp [w,dot]; ring
  have wt : cross ν w = cross ν z-k*cross ν a := by simp [w,cross]; ring
  by_cases h : dot z ν ≤ -l/2+3
  · have hn' : dot (d-w) ν = dot d ν - dot w ν := by simp [dot]; ring
    have ht' : cross ν (d-w) = cross ν d - cross ν w := by simp [cross]; ring
    have hx : d-w ∈ X := by
      apply collar_in hc (show Lattice B.b (d-w) from latticeDiff hs.ld hw)
      · rw [hn',wn]
        constructor <;> linarith only [hs.dn,hkn,h,hn,hg.long]
      · rw [ht',wt]
        constructor <;> linarith only [hs.dy,hkt]
      left
      rw [hn',wn]
      linarith only [hs.dn,hkn,hn,hg.collar]
    have he : place a d (k,true) (d-w) = z := by simp [place,w]
    exact he ▸ (neighbor_in (a:=a) (d:=d) hi (k:=(k,true)) hk hx)
  have hx : w ∈ X := by
    apply collar_in hc hw
    · rw [wn]
      constructor <;> linarith only [hn,hkn,h]
    · rw [wt]
      constructor <;> linarith only [hkt]
    right
    rw [wt]
    exact hkr (ho.resolve_left h)
  have he : place a d (k,false) w = z := by simp [place,w]
  exact he ▸ (neighbor_in (a:=a) (d:=d) hi (k:=(k,false)) hk hx)

def corner (ν : Pt) (l m : ℝ) (x : Pt) : Prop :=
  (-m-2 ≤ dot x ν ∧ dot x ν ≤ m) ∧
    (cross ν x ≤ -l/2+m ∨ l/2-m ≤ cross ν x)

theorem exterior_covered {B : Bulk ℝ} {ν a d x z : Pt} {l m : ℝ} {X : Config ℝ}
    {N : ℕ} {i : CopyId} (hi : central N i) (hu : unit ν)
    (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (hx : x ∈ X) (hgood : ¬corner ν l m x)
    (hz : Lattice B.b z) (ho : outer ν l z) (hd : d2 x z ≤ m*m) :
    place a d i z ∈ copies a d X N := by
  obtain ⟨⟨x1,x2⟩,⟨x3,x4⟩⟩ := hc.2.1 _ hx
  obtain ⟨hn,ht⟩ := projections (frame hu) (by linarith [hg.mlo] : 0 ≤ m) hd
  have hl := hg.large
  have hy : dot z ν ≤ -l/2+3 ∨ ¬ inInterval l (cross ν z) := by
    by_cases h : dot z ν ≤ -l/2+3
    · exact Or.inl h
    exact Or.inr (fun h' => ho.2 ⟨⟨by linarith,by linarith [ho.1]⟩,h'⟩)
  apply reference_covered hi hg hs hc hz _ _ hy
  · refine ⟨by linarith,?_⟩
    by_contra! h
    apply hgood
    refine ⟨⟨by linarith,by linarith [ho.1]⟩,?_⟩
    have ht' := hy.resolve_left (by linarith)
    by_contra! h'
    apply ht'
    unfold inInterval
    constructor <;> linarith
  constructor <;> linarith

end PlanarLJ.RealCheck
