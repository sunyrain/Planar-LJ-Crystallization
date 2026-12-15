import GridBridge
import LJ.Equation20
import SlopeTable
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

theorem intR_real (n : ℤ) : (intR n : ℝ) = (n : ℝ) := by
  unfold intR
  rw [natR_real, natR_real]
  exact_mod_cast Int.toNat_sub_toNat_neg n

private theorem cap_zero_one {a : ℝ} (ha : 106091 < 100000*a) (hu : 1000*a < 1061) :
    10^12 * |lj a 1| ≤ 996290000000 := by
  have h1 : a^2 - 2*a < 0 := by nlinarith
  simp only [lj, one_pow, div_one, abs_of_neg h1]
  nlinarith [sq_nonneg (a-106091/100000)]

private theorem cap_far {a : ℝ} (ha : 106091 < 100000*a) (hu : 1000*a < 1061)
    {n : ℕ} (hn : 2 ≤ n) :
    10^12 * |lj a n| ≤ (weightCap n : ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h3 : (8:ℝ) ≤ (n:ℝ)^3 := by
    simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn' 3
  let t : ℝ := a/(n:ℝ)^3
  let u : ℝ := 1061/(1000*(n:ℝ)^3)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hu' : u ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have htu : t ≤ u := by
    unfold t u
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu.le (by positivity : 0 ≤ (n:ℝ)^3)]
  have hneg : t^2 - 2*t < 0 := by nlinarith
  have hm : |lj a n| ≤ 2*u-u^2 := by
    change |t^2-2*t| ≤ _
    rw [abs_of_neg hneg]
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ 2-t-u by linarith)]
  have hs : 1061 ≤ 2000*n^3 := by
    have : 1 ≤ n^3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hf := Nat.lt_mul_div_succ (1061 * (2000*n^3 - 1061) * 10^6)
    (show 0 < n^6 by positivity)
  rw [show 1061 * (2000*n^3 - 1061) * 10^6 / n^6 + 1 = weightCap n by
      rw [weightCap,if_neg (by omega),if_neg (by omega)]] at hf
  have hi := (Nat.cast_lt (α := ℝ)).mpr hf
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs] at hi
  push_cast at hi
  have he : (n:ℝ)^6 * (10^12 * (2*u-u^2)) =
      1061 * (2000*(n:ℝ)^3-1061) * 1000000 := by
    unfold u
    field_simp
    ring
  apply le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 10^12))
  exact le_of_mul_le_mul_left (he.trans_le hi.le) (by positivity)

theorem weight_cap {B : Bulk ℝ} (hb : B.correct) (p : Pt) (n : ℕ)
    (h : norm2 p = natR n) : 10^12 * frozenWeight B p ≤ (weightCap n : ℝ) := by
  obtain ⟨ha,hu⟩ := strictRatio hb
  rw [frozenWeight,abs_modR,h,natR_real]
  by_cases hz : n = 0
  · subst n
    norm_num [weightCap,lj]
  by_cases ho : n = 1
  · subst n
    norm_num [weightCap]
    simpa only [show (10:ℝ)^12 = 1000000000000 by norm_num] using cap_zero_one ha hu
  exact cap_far ha hu (by omega)

/-- Coordinates x,y in this chart represent the physical vector (x,y/√3). -/
def vec (b x y : ℝ) : Pt := (x,2*b*y/3)
def chartSum (B : Bulk ℝ) (x y : ℝ) :=
  boxSum B.b (directionalMoment B (vec B.b x y)) 32

private theorem term_cap {B : Bulk ℝ} (hb : B.correct) (s i j : ℤ) :
    10^13 * directionalMoment B (vec B.b 1 (s/5))
      (latticePoint B.b (intR i) (intR j)) ≤ (slopeEntry s i j : ℝ) := by
  let p := latticePoint B.b (intR i) (intR j)
  have he : ((5*(2*i+j)+s*j : ℤ) : ℝ) = 10*dot p (vec B.b 1 (s/5)) := by
    simp only [p,vec,dot,latticePoint,intR_real]
    push_cast
    nlinarith only [congrArg (fun r : ℝ => r * (j:ℝ) * (s:ℝ)) hb.2.1]
  have h := weight_cap hb p _ (formMetric hb.2.1 i j)
  rw [slopeEntry,Nat.cast_mul,Int.cast_natAbs,Int.cast_abs,he,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 10),directionalMoment,abs_modR]
  change 10^13 * (|dot p _| * frozenWeight B p) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (dot p (vec B.b 1 (s/5))))]

theorem slope_cap {B : Bulk ℝ} (hb : B.correct) (s : ℤ) :
    10^13 * chartSum B 1 (s/5) ≤ (slopeTotal s : ℝ) := by
  rw [chartSum, boxSum, ← vsumPerm (enumerateBox B.b 32), sumFlat, ← axisMap,
      ← natR_real, slopeTotal, mapNatSum]
  simp only [sumMap,← sum_mul,mapNatSum]
  apply sumCompare
  intro i _
  apply sumCompare
  intro j _
  rw [natR_real]
  exact term_cap hb _ _ _

end PlanarLJ.RealCheck
