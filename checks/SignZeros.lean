import SignActual
import SignBend
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet}
variable (h : SignLaw B K p) (hp : Tracks B p) (hi : SignInputs B p)
variable (hcompact : ∀ (b : Bool) (s : ℝ), (if b then 1/50 else (131/100:ℝ)^2) ≤ s →
  s ≤ 29/2 → ¬ Node s → 0 < p b false 0 s)
include h hp hi

/-- The mean value theorem uses only continuity at the origin. -/
theorem initial_linear {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 0.02) :
    0.098*s ≤ gapNorm B K true false s := by
  have hz : gapNorm B K true false 0 = 0 := by
    simp [gapNorm,weightedDual,(h.endpoints hi).1]
  rcases hs.eq_or_lt with rfl|hs
  · simp [hz]
  have hc : ContinuousOn (gapNorm B K true false) (Set.Icc 0 s) := by
    have hv := (K.reverse h.bulk).scalar_cont.mono
      (Set.Icc_subset_Ici_self (a := (0:ℝ)) (b := s))
    unfold gapNorm weightedDual
    simp only [if_true,Bool.false_eq_true,if_false,sub_zero]
    exact ((show Continuous (fun s => Real.exp (rate*s)) by fun_prop).continuousOn.mul hv).div_const _
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ (p true false 1) hs hc
    (fun _ h' => h.first true false h'.1)
  rw [hz,sub_zero,sub_zero] at he
  apply (le_div_iff₀ hs).mp
  rw [← he]
  have hw : waveError t 1 ≤ 0.002 := (wave_anti 1 ht.1.le).trans (by
    norm_num [waveError,fastPrice,slowPrice])
  have hl := (abs_le.mp (hp true false 1 t (by decide) ht.1)).1
  have hu' := ht.2.le.trans hu
  linarith only [hl,hw,lap_origin h.bulk ht.1 hu',start_trig h.bulk ht.1 hu']

include hcompact

/-- Direct distances start at 1.31². On the dual side, zero is itself
a marked integer and hence excluded by the non-node hypothesis. -/
theorem off_nodes (b : Bool) (s : ℝ) (hs : (if b then 0 else (131/100:ℝ)^2) ≤ s)
    (hne : ¬Node s) : 0 < gapNorm B K b false s := by
  have hs' : 0 < s := by
    apply lt_of_le_of_ne (by split at hs <;> linarith)
    rintro rfl
    exact hne ⟨0,by simp,by decide⟩
  rcases le_total (29/2) s with ht|ht
  · obtain ⟨n,hn,hz⟩ := quantitative_tail zero_lt_one (h.tail_test hi b) (h.nodes b)
      (by split <;> norm_num) ht
    have hd : s ≠ n := fun e => hne (e.symm ▸ hn)
    exact lt_of_lt_of_le (mul_pos (by split <;> norm_num) (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hd))) hz
  by_cases hc : (if b then 1/50 else (131/100:ℝ)^2) ≤ s
  · rw [← h.value _ _ _ hs']
    exact hcompact b s hc ht hne
  cases b
  · exact (hc hs).elim
  exact lt_of_lt_of_le (mul_pos (by norm_num) hs') (initial_linear h hp hi hs'.le
    (by norm_num at hc; linarith))

/-- The zero sets are determined by interpolation, including the
additional marked integers which are not squared lattice lengths. -/
theorem zeros_closed (b : Bool) (s : ℝ) (hs : (if b then 0 else (131/100:ℝ)^2) ≤ s) :
    gapNorm B K b false s = 0 ↔ Node s := by
  constructor
  · intro hz
    by_contra hn
    exact (off_nodes h hp hi hcompact b s hs hn).ne' hz
  rintro ⟨n,rfl,hn⟩
  have hm : Node (n:ℝ) := ⟨n,rfl,hn⟩
  cases b
  · have h₁ : (1:ℤ) < n := by
      exact_mod_cast (show (1:ℝ) < n by norm_num at hs; linarith)
    exact (h.nodes false _ hm (by
      change (2:ℝ) ≤ n
      exact_mod_cast (show (2:ℤ) ≤ n by omega))).1
  by_cases hz : n = 0
  · simp [hz,gapNorm,weightedDual,(h.endpoints hi).1]
  have h₀ : (0:ℤ) ≤ n := by exact_mod_cast (show (0:ℝ) ≤ n from hs)
  exact (h.nodes true _ hm (by
    change (1:ℝ) ≤ n
    exact_mod_cast (show (1:ℤ) ≤ n by omega))).1

theorem zeros (b : Bool) (s : ℝ) (hs : (if b then 0 else (131/100:ℝ)^2) < s) :
    gapNorm B K b false s = 0 ↔ Node s :=
  zeros_closed h hp hi hcompact b s hs.le

end Interpolation

end PlanarLJ.Spectral
