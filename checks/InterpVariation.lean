import InterpRates
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- u is the unit-interval parameter. The concrete frequency is ju/18.
Split into |j| pieces of equal length for either sign of j. -/
def cut (n i : ℕ) : ℝ := i/(n:ℝ)
def shape (e : Bool) (n : ℕ) (u : ℝ) :=
  if e then Real.pi/18*n else (Real.pi/18*n)^2*(1-u)

def bandMass (e : Bool) (n i : ℕ) :=
  if e then Real.pi/18 else (Real.pi/18)^2*((n:ℝ)-i-1/2)

def variation (e : Bool) (n : ℕ) (cost : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, bandMass e n i * cost i

theorem abs_grid (j : ℤ) : |gridFreq j| = (j.natAbs:ℝ)/18 := by
  rw [gridFreq,abs_div,Int.cast_natAbs,Int.cast_abs,abs_of_pos (by norm_num : (0:ℝ) < 18)]

theorem mode_range {j : ℤ} (hj : j ∈ modes) : j.natAbs ≤ 15 := by
  simp only [modes,Finset.mem_Icc] at hj
  omega

theorem cut_mono {n i : ℕ} (h : i < n) :
    0 ≤ cut n i ∧ cut n i ≤ cut n (i+1) ∧ cut n (i+1) ≤ 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold cut
  rw [div_le_one hn]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast i.le_succ) hn.le,
    by exact_mod_cast h⟩

theorem in_band {j : ℤ} {i : ℕ} (hi : i < j.natAbs) {u : ℝ}
    (hu : u ∈ Set.Icc (cut j.natAbs i) (cut j.natAbs (i+1))) :
    u ∈ Set.Icc (0:ℝ) 1 ∧
    |gridFreq i| ≤ |gridFreq j*u| ∧ |gridFreq j*u| ≤ |gridFreq (i+1:ℕ)| := by
  obtain ⟨hl,_,hr⟩ := cut_mono hi
  have hn : 0 < (j.natAbs:ℝ) := by exact_mod_cast (show 0 < j.natAbs by omega)
  have ht : u ∈ Set.Icc (0:ℝ) 1 := ⟨hl.trans hu.1,hu.2.trans hr⟩
  refine ⟨ht,?_⟩
  rw [abs_mul,abs_of_nonneg ht.1,abs_grid,abs_grid,abs_grid,Int.natAbs_natCast,
    Int.natAbs_natCast]
  have hl' := (div_le_iff₀ hn).mp hu.1
  have hr' := (le_div_iff₀ hn).mp hu.2
  constructor <;> linarith only [hl',hr']

theorem band_mass (e : Bool) {n i : ℕ} (hi : i < n) :
    (∫ u in cut n i..cut n (i+1), shape e n u) = bandMass e n i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  cases e
  · simp only [shape,bandMass,Bool.false_eq_true,if_false]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x) (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),integral_id,
      intervalIntegral.integral_const,smul_eq_mul]
    unfold cut
    push_cast
    field_simp
    ring
  simp only [shape,bandMass,if_true,intervalIntegral.integral_const,smul_eq_mul,cut,Nat.cast_add,
    Nat.cast_one]
  field_simp
  ring

theorem variation_bound {f : ℝ → ℝ} (hf : Continuous f) (e : Bool) {n : ℕ}
    (hn : 0 < n) (m : ℝ) (cost : ℕ → ℝ)
    (h : ∀ i < n, ∀ u ∈ Set.Icc (cut n i) (cut n (i+1)), f u ≤ m * shape e n u * cost i) :
    (∫ u, f u ∂smallMeasure) ≤ m * variation e n cost := by
  have hh := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := cut n) (n := n) (fun _ _ => hf.intervalIntegrable _ _)
  rw [show cut n 0 = 0 by simp [cut],
      show cut n n = 1 by exact div_self (by exact_mod_cast hn.ne'),
      intervalIntegral.integral_of_le zero_le_one] at hh
  rw [smallMeasure,← hh,variation,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hg : Continuous (fun u => m * shape e n u * cost i) := by
    cases e <;> simp only [shape,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  apply (intervalIntegral.integral_mono_on (cut_mono hi').2.1
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) (h i hi')).trans
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    band_mass e hi',mul_assoc]

end Interpolation

end PlanarLJ.Spectral
