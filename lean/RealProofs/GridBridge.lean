import LJ.Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open MeasureTheory Filter Topology Set PlanarLJ.Model
noncomputable section

/- Relating the abstract lattice definitions to Mathlib, without modifying LJ. -/
namespace PlanarLJ.RealCheck
abbrev Pt := ℝ × ℝ

theorem natR_real (n : ℕ) : (natR n : ℝ) = (n : ℝ) := by
  unfold natR
  induction n with
  | zero => rw [Window.embed, Nat.cast_zero]
  | succ n ih => rw [Window.embed, ih, Nat.cast_succ]

theorem realField : RealField ℝ Real.sqrt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S ne bd
    have h := isLUB_csSup (s := {x | S x}) ne bd
    exact ⟨_, fun _ hx => h.1 hx, fun _ h' => h.2 (fun _ hx => h' _ hx)⟩
  · intro a
    obtain ⟨n,h⟩ := exists_nat_gt a
    exact ⟨n, by rwa [natR_real]⟩
  · intro a ha
    exact ⟨Real.sqrt_nonneg _, by rw [← pow_two, Real.sq_sqrt ha]⟩
  · exact fun _ ha => Real.sqrt_eq_zero_of_nonpos ha.le

theorem abs_modR (x : ℝ) : modR x = |x| := by
  unfold modR
  split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm

theorem limit_iff {f : ℕ → ℝ} {l : ℝ} : Model.limit f l ↔ Tendsto f atTop (𝓝 l) := by
  simp only [Model.limit, Extraction.Eventually, Model.close, abs_modR, Metric.tendsto_nhds,
    Real.dist_eq, eventually_atTop]

private theorem vsum_range (N : ℕ) (g : ℕ → ℝ) :
    vsum (List.range N) g = ∑ i ∈ Finset.range N, g i := by
  rw [← List.toFinset_range, List.sum_toFinset g List.nodup_range]
  generalize List.range N = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change g a + vsum l g = _
    rw [ih, List.map_cons, List.sum_cons]

def base (k i : ℕ) := (i : ℝ) / k - k
def indices (k : ℕ) := Finset.range (2*k*k)
def window (k i : ℕ) := Ico (base k i) (base k i + 1/(k:ℝ))
def tile (k i j : ℕ) := window k i ×ˢ window k j
def piece (f : Pt → ℝ) (k i j : ℕ) :=
  (tile k i j).indicator (fun _ => f (base k i, base k j))
def step (f : Pt → ℝ) (k : ℕ) (x : Pt) :=
  ∑ i ∈ indices k, ∑ j ∈ indices k, piece f k i j x

private theorem piece_int (f : Pt → ℝ) (k i j : ℕ) : Integrable (piece f k i j) volume := by
  apply (integrable_indicator_iff (measurableSet_Ico.prod measurableSet_Ico)).mpr
  refine integrableOn_const ?_
  exact (measure_mono (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)).trans_lt
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top |>.ne

theorem step_int (f : Pt → ℝ) (k : ℕ) : Integrable (step f k) volume :=
  integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => piece_int f k i j

private theorem area_window (k i : ℕ) : volume.real (window k i) = 1/(k:ℝ) := by
  unfold window
  rw [Real.volume_real_Ico_of_le (le_add_of_nonneg_right (by positivity)), add_sub_cancel_left]

private theorem piece_eval (f : Pt → ℝ) (k i j : ℕ) :
    (∫ x, piece f k i j x) = f (base k i, base k j) / ((k:ℝ)*k) := by
  unfold piece
  have hmeas : MeasurableSet (tile k i j) := measurableSet_Ico.prod measurableSet_Ico
  rw [integral_indicator_const _ hmeas, smul_eq_mul]
  have ht : volume.real (tile k i j) = volume.real (window k i) * volume.real (window k j) := by
    change ((volume.prod volume) (window k i ×ˢ window k j)).toReal = _
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  rw [ht, area_window, area_window]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem integral_step (f : Pt → ℝ) (k : ℕ) : (∫ x, step f k x) = quad f k := by
  unfold step
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => piece_int f k i j)]
  simp only [integral_finset_sum _ (fun j _ => piece_int f k _ j), piece_eval,
    ← Finset.sum_div, quad, natR_real, vsum_range, indices, base]

end PlanarLJ.RealCheck
