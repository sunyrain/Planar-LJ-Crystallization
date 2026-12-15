import WindowAudit.Marked
import Mathlib.Tactic.LinearCombination

/-! Defect counting in Section 2.3. The pointwise weights are the manuscript
    weights, including their jumps at 0.93 and 1.31. We keep the energy and
    triangulation hypotheses visible when deriving the marked-window limit. -/

noncomputable section
open Finset Classical MeasureTheory Filter Topology
namespace WindowAudit

def firstShift : ℝ := 445/1000
def defectRatio (r : ℝ) := (r-1)^2/r^8
def bondWeight (r : ℝ) : ℝ :=
  if r < 93/100 then 32*defectRatio r else
    if r < 131/100 then 36*defectRatio r else firstShift

theorem weight_near {r : ℝ} (hl : 98/100 ≤ r) (hu : r ≤ 102/100) :
    30 * (r-1)^2 ≤ bondWeight r := by
  have hp : 0 < r := by linarith
  rw [bondWeight,if_neg (by linarith),if_pos (by linarith),defectRatio,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h : 30*r^8 ≤ 36 := by linarith [pow_le_pow_left₀ hp.le hu 8]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (r-1))]

theorem weight_short {r : ℝ} (hl : 0 < r) (hu : r < 98/100) :
    3/250 ≤ bondWeight r := by
  have h1 : r^8 ≤ 1 := by simpa using pow_le_pow_left₀ hl.le (show r ≤ 1 by linarith) 8
  have h2 : (1/50:ℝ)^2 ≤ (r-1)^2 := by
    rw [sub_sq_comm]; exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h3 : 1/2500 ≤ defectRatio r := by
    rw [defectRatio,le_div_iff₀ (by positivity)]
    linarith
  rw [bondWeight]
  split_ifs <;> unfold firstShift at * <;> linarith

theorem weight_long {r : ℝ} (hl : 102/100 < r) :
    3/250 ≤ bondWeight r := by
  have hp : 0 < r := by linarith
  rw [bondWeight,if_neg (by linarith)]
  split
  · rename_i hu
    let a : ℝ := 102/100
    have ha : 0 < a := by unfold a; norm_num
    have h : (r+a)*(r^2+a^2) ≤ 7 := by
      unfold a
      have h1 : r+102/100 ≤ (131:ℝ)/100+102/100 := by linarith
      have h2 : r^2+(102/100:ℝ)^2 ≤ (131/100:ℝ)^2+(102/100:ℝ)^2 :=
        add_le_add_right (pow_le_pow_left₀ hp.le hu.le 2) _
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (by norm_num)
    have hd : a < r := hl
    have h4 : r^4-a^4 ≤ 7*(r-a) := by
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hd.le)]
    have h5 : r^4 ≤ (547:ℝ)/10 * (r-1) := by
      unfold a at h4
      linarith
    have h6 := pow_le_pow_left₀ (pow_nonneg hp.le 4) h5 2
    rw [defectRatio,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h6,sq_nonneg (r-1)]
  · unfold firstShift; norm_num

theorem weight_far {e : Edge} (hl : 0 < lengthE e) (hf : ¬nearUnit e) :
    3/250 ≤ bondWeight (lengthE e) := by
  by_cases h : 98/100 ≤ lengthE e
  · exact weight_long (lt_of_not_ge fun hs => hf ⟨h,hs⟩)
  exact weight_short hl (lt_of_not_ge h)

def otherEdges (E : Finset Edge) := E.filter (fun e => ¬nearUnit e)
def bondSum (E : Finset Edge) := ∑ e ∈ E, bondWeight (lengthE e)

theorem weight_count {E : Finset Edge} (hl : ∀ e ∈ E, 0 < lengthE e) :
    30 * strainSum E + 3/250 * (otherEdges E).card ≤ bondSum E := by
  have h₁ : 30 * strainSum E ≤ ∑ e ∈ E.filter nearUnit, bondWeight (lengthE e) := by
    rw [strainSum,mul_sum]
    refine sum_le_sum fun e he => ?_
    exact weight_near (mem_filter.mp he).2.1 (mem_filter.mp he).2.2
  have h₂ : 3/250 * (otherEdges E).card ≤ ∑ e ∈ otherEdges E, bondWeight (lengthE e) := by
    have h := sum_le_sum (s := otherEdges E) (f:=fun _ => (3:ℝ)/250)
      (g:=fun e => bondWeight (lengthE e)) fun e he =>
      weight_far (hl e (mem_filter.mp he).1) (mem_filter.mp he).2
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    exact h
  exact (add_le_add h₁ h₂).trans_eq (sum_filter_add_sum_filter_not E nearUnit _)

/-- The charge list for each exceptional edge records at most two incident
    bad faces, with at most four distinct vertices in their union. -/
theorem charged_cover {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset Edge) (B hull : Finset α) (bad : Finset β)
    (faces : Edge → Finset β) (vertices : Edge → Finset α)
    (hf : bad ⊆ E.biUnion faces) (hv : B ⊆ hull ∪ E.biUnion vertices)
    (h2 : ∀ e ∈ E, (faces e).card ≤ 2)
    (h4 : ∀ e ∈ E, (vertices e).card ≤ 4) :
    B.card + bad.card ≤ hull.card + 6*E.card := by
  have h₁ : bad.card ≤ E.card*2 := calc
    _ ≤ ∑ e ∈ E, (faces e).card := (card_le_card hf).trans card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := sum_le_sum h2
    _ = _ := by simp
  have h₂ : B.card ≤ hull.card + E.card*4 := calc
    _ ≤ hull.card + (E.biUnion vertices).card :=
      (card_le_card hv).trans (card_union_le _ _)
    _ ≤ hull.card + ∑ e ∈ E, (vertices e).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ hull.card + ∑ _e ∈ E, 4 := Nat.add_le_add_left (sum_le_sum h4) _
    _ = _ := by simp
  omega

/-- The two inputs are incidence counting and the energy inequality (4)
    after dropping its nonnegative quadratic form. -/
theorem defect_bound_500 {B : Finset P} {E : Finset Edge} {bad h : ℕ} {Δ : ℝ}
    (hl : ∀ e ∈ E, 0 < lengthE e)
    (cover : B.card + bad ≤ h + 6*(otherEdges E).card)
    (energy : firstShift * (h + 3) + bondSum E ≤ Δ) :
    B.card + (bad : ℝ) + strainSum E ≤ 500 * Δ := by
  have hc : (B.card:ℝ) + bad ≤ h + 6*((otherEdges E).card:ℝ) := by exact_mod_cast cover
  unfold firstShift at energy
  linarith [weight_count hl,strain_nonneg E, Nat.cast_nonneg (α:=ℝ) h]

theorem energy_to_marked {B : Finset P} {E : Finset Edge} {bad h : ℕ} {Δ ε H δ : ℝ}
    (hl : ∀ e ∈ E, 0 < lengthE e)
    (cover : B.card + bad ≤ h + 6*(otherEdges E).card)
    (energy : firstShift * (h + 3) + bondSum E ≤ Δ)
    (he : 0 < ε) (hH : 0 ≤ H) (hδ : 0 < δ) :
    volume (excluded (marked B E δ) ε H) ≤
      ENNReal.ofReal ((Real.pi*H^2*(1+2/δ^2)*(500*ε*Δ))*ε) := by
  apply marked_area B E he hH hδ
  have hi := defect_bound_500 hl cover energy
  have hi' : B.card + strainSum E ≤ 500*Δ := by linarith [Nat.cast_nonneg (α:=ℝ) bad]
  linarith only [mul_le_mul_of_nonneg_left hi' he.le]

end WindowAudit
