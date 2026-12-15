import GlueLocal
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


open Classical

/-- A point in several images contributes just once. For one source
we pay the actual row, and for the remaining sources we use nonnegativity. -/
theorem image_budget {I : Type} [DecidableEq I] (S : Finset I) (Z : Finset Pt)
    (g : I → Pt) (cost : I → ℝ) (f : Pt → ℝ)
    (hin : ∀ i ∈ S, g i ∈ Z) (hout : ∀ x ∈ Z, ∃ i ∈ S, g i = x)
    (hpay : ∀ i ∈ S, f (g i) ≤ cost i)
    (hdup : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i = g j → 0 ≤ cost i) :
    (∑ x ∈ Z, f x) ≤ ∑ i ∈ S, cost i := by
  rw [← Finset.sum_fiberwise_of_maps_to hin cost]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨i,hi,he⟩ := hout x hx
  rw [← Finset.add_sum_erase _ cost (Finset.mem_filter.mpr ⟨hi,he⟩)]
  refine le_add_of_le_of_nonneg (he ▸ hpay i hi) (Finset.sum_nonneg ?_)
  intro j hj
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  obtain ⟨hj'',he'⟩ := Finset.mem_filter.mp hj'
  exact hdup j hj'' i hi hne (he'.trans he.symm)

def fixedCut (p : Prop) : ℝ := if p then 23 else 0

theorem fixedCut_pos (p : Prop) : 0 ≤ fixedCut p := by
  unfold fixedCut
  split <;> norm_num

def rowCharge (B : Bulk ℝ) (ν : Pt) (l : ℝ) (X : Config ℝ) (N m k : ℕ)
    (i : CopyId) (x : Pt) :=
  cellRow B ν l X k x + 5000/(m:ℝ)^4 + fixedCut (corner ν l m x) + fixedCut (¬central N i)

theorem charge_upper {B : Bulk ℝ} {ν a d : Pt} {l : ℝ} {X : Config ℝ} {m : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (N k : ℕ) :
    energy B (copies a d X N).toList - (copies a d X N).toList.length * eStar B ≤
      ∑ i ∈ stripIds N, vsum X (rowCharge B ν l X N m k i) := by
  rw [← rowDelta_sum,vsum_toList]
  simp_rw [vsum_finset hc.1]
  let S := stripIds N ×ˢ X.toFinset
  let g (p : CopyId × Pt) := place a d p.1 p.2
  let C (p : CopyId × Pt) := rowCharge B ν l X N m k p.1 p.2
  have memS (i : CopyId) (x : Pt) : (i,x) ∈ S ↔ i ∈ stripIds N ∧ x ∈ X := by
    simp [S]
  have he : (∑ i ∈ stripIds N, ∑ x ∈ X.toFinset, rowCharge B ν l X N m k i x) =
      ∑ p ∈ S, C p := by rw [Finset.sum_product]
  rw [he]
  apply image_budget S _ g C
  · rintro ⟨i,x⟩ h
    obtain ⟨hi,hx⟩ := (memS _ _).mp h
    exact copy_in hi hx
  · intro w hw
    obtain ⟨i,hi,x,hx,hh⟩ := mem_copies.mp hw
    exact ⟨(i,x),(memS _ _).mpr ⟨hi,hx⟩,hh⟩
  · rintro ⟨i,x⟩ h
    obtain ⟨hi,hx⟩ := (memS _ _).mp h
    simp only [g,C,rowCharge]
    have h₀ : (0:ℝ) ≤ 5000/(m:ℝ)^4 := by positivity
    have hbnd := row_crude hb hu hg hs hc hi hx k
    by_cases h₁ : central N i
    · by_cases h₂ : corner ν l m x
      · have he' : fixedCut (corner ν l m x) = 23 := if_pos h₂
        linarith only [hbnd,h₀,he',fixedCut_pos (¬central N i)]
      linarith only [row_fine hb hu hg hs hc h₁ hx h₂ k,fixedCut_pos (corner ν l m x),
        fixedCut_pos (¬central N i)]
    have he' : fixedCut (¬central N i) = 23 := if_pos h₁
    linarith only [hbnd,h₀,he',fixedCut_pos (corner ν l m x)]
  rintro ⟨i,x⟩ h ⟨j,y⟩ h' hne hsame
  obtain ⟨_,hx⟩ := (memS _ _).mp h
  obtain ⟨_,hy⟩ := (memS _ _).mp h'
  change place a d i x = place a d j y at hsame
  have hij : i ≠ j := by
    rintro rfl
    exact hne (Prod.ext rfl (place_inj a d i hsame))
  have hr := near_rim hu hg.large hs hij (hc.2.1 _ hx) (hc.2.1 _ hy)
    (by rw [hsame]; simp [d2,csub,norm2,dot])
  exact add_nonneg (add_nonneg (overlap_cost hb hu hg hc hx hr k) (fixedCut_pos _))
    (fixedCut_pos _)

end PlanarLJ.RealCheck
