import SignProofShort
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

theorem strict_anchor {f g : ℝ → ℝ} {a s : ℝ} (h₀ : f a = 0) (h₁ : g a = 0)
    (hf : ∀ t ∈ Set.uIcc a s, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.uIcc a s, ∃ r, HasDerivAt g r t ∧ 0 < r) (hn : s ≠ a) :
    0 < f s := by
  have hx : StrictMonoOn g (Set.uIcc a s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      obtain ⟨_,hd,_⟩ := hg t ht
      exact hd.continuousAt.continuousWithinAt
    intro t ht
    obtain ⟨_,hd,hp⟩ := hg t (interior_subset ht)
    rwa [hd.deriv]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [Set.uIcc_of_ge h.le] at hf hx
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
    have hh := hx (Set.Ioo_subset_Icc_self ht) (Set.right_mem_Icc.mpr h.le) ht.2
    rw [h₁,he,h₀,div_lt_iff₀ (by linarith : 0 < a-s)] at hh
    linarith
  rw [Set.uIcc_of_le h.le] at hf hx
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Set.Ioo_subset_Icc_self hx))
  have hh := hx (Set.left_mem_Icc.mpr h.le) (Set.Ioo_subset_Icc_self ht) ht.1
  rw [h₁,he,h₀,lt_div_iff₀ (by linarith : 0 < s-a)] at hh
  linarith

namespace SignLaw

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet} {s : ℝ} (h : SignLaw B K p)
include h

theorem nodes (b : Bool) : Contacts (gapNorm B K b false) (if b then 1 else 2) := by
  have hc : Contacts (if b then weightedDual (K.V B) else direct B (K.H B) rate 0)
      (if b then 1 else 2) := by
    cases b
    · exact h.contacts.directSide
    exact h.contacts.dual
  intro n hn hl
  obtain ⟨hv,hd⟩ := hc n hn hl
  unfold gapNorm
  cases b <;>
    simp only [Bool.false_eq_true,if_false,if_true,sub_zero] at hv hd ⊢ <;>
    exact ⟨by rw [hv,zero_div],by simpa only [zero_div] using hd.div_const (unitCost B)⟩

theorem at_contact (b : Bool) {n : ℝ} (hn : Node n)
    (hl : (if b then 1 else 2 : ℝ) ≤ n) :
    p b false 0 n = 0 ∧ p b false 1 n = 0 := by
  have hp : 0 < n := (show 0 < (if b then 1 else 2 : ℝ) by split <;> norm_num).trans_le hl
  obtain ⟨hv,hd⟩ := h.nodes b n hn hl
  refine ⟨(h.value _ _ _ hp).trans hv, (h.step b false 0 n hp).unique ?_⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with x hx
  exact h.value _ _ _ hx

theorem from_contact (b : Bool) {n : ℝ} (hn : Node n)
    (hl : (if b then 1 else 2 : ℝ) ≤ n) (hs : 0 < s)
    (hcurv : ∀ t ∈ Set.uIcc n s, 0 < p b false 2 t) :
    0 ≤ p b false 0 s ∧ (¬ Node s → 0 < p b false 0 s) := by
  have hp : 0 < n := (show 0 < (if b then 1 else 2 : ℝ) by split <;> norm_num).trans_le hl
  have hpos (t) (ht : t ∈ Set.uIcc n s) : 0 < t := (lt_min hp hs).trans_le ht.1
  obtain ⟨hv,hd⟩ := h.at_contact b hn hl
  by_cases he : s = n
  · subst s
    exact ⟨hv.ge,fun h => (h hn).elim⟩
  have hx := strict_anchor hv hd (s := s) (fun t ht => h.step b false 0 t (hpos t ht))
    (fun t ht => ⟨_,h.step b false 1 t (hpos t ht),hcurv t ht⟩) he
  exact ⟨hx.le,fun _ => hx⟩

theorem first (b c : Bool) (hs : 0 < s) :
    HasDerivAt (gapNorm B K b c) (p b c 1 s) s := by
  apply (h.step b c 0 s hs).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (h.value _ _ _ ht).symm

theorem second (b c : Bool) (hs : 0 < s) :
    HasDerivAt (deriv (gapNorm B K b c)) (p b c 2 s) s := by
  apply (h.step b c 1 s hs).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht
  exact (h.first _ _ ht).deriv

theorem tail_test (hi : SignInputs B p) (b : Bool) :
    TailTest (gapNorm B K b false) 1 := by
  have he : residuePart (gapNorm B K b false) 1 = gapNorm B K b true := by
    funext x
    simp only [gapNorm,residuePart,Bool.false_eq_true,if_false,if_true,slowP,sub_zero,one_mul]
  intro t ht
  have hp : 0 < t := by linarith
  have h₁ := h.first b true hp
  have h₂ := h.second b true hp
  rw [he,Twice,h₁.deriv,h₂.deriv,mul_one]
  exact ⟨⟨h₁,h₂⟩,hi.tail b t ht⟩

theorem gap_nonneg (hi : SignInputs B p) (b : Bool)
    (hs : (if b then 1/50 else (131/100:ℝ)^2) ≤ s) :
    0 ≤ gapNorm B K b false s := by
  rcases le_total s (29/2) with h₁ | h₁
  · have hp : 0 < s := by split at hs <;> linarith
    rw [← h.value _ _ _ hp]
    exact hi.compact b s hs h₁
  exact tail_sign zero_lt_one (h.tail_test hi b) (h.nodes b) (by split <;> norm_num) h₁

theorem outer (hi : SignInputs B p) (hs : (131/100:ℝ)^2 ≤ s) :
    K.H B s ≤ lj (alpha B) s := by
  have he := h.gap_nonneg hi false hs
  simp only [gapNorm,Bool.false_eq_true,if_false,sub_zero,direct,zero_add] at he
  rw [le_div_iff₀ (unit_pos h.bulk),zero_mul] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (Real.exp_pos _))

theorem overlap (hi : SignInputs B p) (ha : (12091/10000:ℝ)^2 ≤ s)
    (hb : s ≤ (131/100:ℝ)^2) :
    -penal Real.sqrt (s/2) ≤ lj (alpha B) s - K.H B s := by
  have he := hi.overlap s ha hb
  rw [overlapGap,Short.unweighted h (by linarith)] at he
  linarith only [he]

theorem spectral_away (hi : SignInputs B p) (hs : 1/50 ≤ s) : 0 ≤ K.V B s := by
  have he := h.gap_nonneg hi true hs
  simp only [gapNorm,Bool.false_eq_true,if_false,if_true,sub_zero,weightedDual] at he
  rw [le_div_iff₀ (unit_pos h.bulk),zero_mul] at he
  exact nonneg_of_mul_nonneg_right he (Real.exp_pos _)

end SignLaw

end Interpolation

end PlanarLJ.Spectral
