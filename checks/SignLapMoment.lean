import SignLapJet
import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Laplace

/-- The differentiated integrals do not need an interchange theorem:
the identity follows by a finite recursion on the derivative order. -/
def densityJet (B : Bulk ℝ) (p : ℤ) (j : ℕ) (s y : ℝ) :=
  (rate-qScale B/y)^j * (Real.exp (rate*s) * dens p (qScale B*s) y)

variable {B : Bulk ℝ} {x s y : ℝ}

theorem density_step (B : Bulk ℝ) (p : ℤ) (j : ℕ) (s y : ℝ) :
    densityJet B p (j+1) s y =
      rate*densityJet B p j s y - qScale B*densityJet B (p-1) j s y := by
  by_cases hy : y = 0
  · simp only [densityJet,dens,if_pos hy,mul_zero,sub_zero]
  simp only [densityJet,dens,if_neg hy,pow_succ,zpow_sub_one₀ hy]
  ring

theorem density_int (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) :
    Integrable (densityJet B p j s) smallMeasure ∧
      (∫ y, densityJet B p j s y ∂smallMeasure) = wJ B p j s := by
  induction j generalizing p with
  | zero =>
    have hz : densityJet B p 0 s = fun y => Real.exp (rate*s) * dens p (qScale B*s) y := by
      funext y; simp only [densityJet,pow_zero,one_mul]
    rw [hz,wJ,J_eq,integral_const_mul]
    exact ⟨(dens_int p (mul_pos (qScale_pos hb) hs)).const_mul _,rfl⟩
  | succ j ih =>
    obtain ⟨ha,ha'⟩ := ih p
    obtain ⟨hc,hc'⟩ := ih (p-1)
    rw [funext (density_step B p j s),integral_sub (ha.const_mul rate) (hc.const_mul (qScale B)),
      integral_const_mul,integral_const_mul,ha',hc']
    exact ⟨(ha.const_mul rate).sub (hc.const_mul (qScale B)),rfl⟩

theorem density_exp (B : Bulk ℝ) (p : ℤ) (j : ℕ) (s : ℝ) (hy : 0 < y) :
    densityJet B p j s y =
      (rate-qScale B/y)^j * y^p * Real.exp ((rate-qScale B/y)*s) := by
  rw [densityJet,dens,if_neg hy.ne',mul_left_comm (Real.exp _),← Real.exp_add,
    show rate*s + -(qScale B*s)/y = (rate-qScale B/y)*s by ring]
  ring

theorem decay_dir (hb : B.correct) (hy : y ∈ Set.Ioc (0:ℝ) 1) : rate-qScale B/y ≤ 0 := by
  rw [sub_nonpos,le_div_iff₀ hy.1]
  exact (mul_le_of_le_one_right rate_range.1 hy.2).trans (by
    linarith only [rate_range.2,(scale_bounds hb).1])

theorem density_bound (hb : B.correct) (p : ℤ) (j : ℕ) (hx : s ≤ x)
    (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    |densityJet B p j x y| ≤ qScale B^j * densityJet B (p-j) 0 s y := by
  have hn := decay_dir hb hy
  have he := Real.exp_monotone (mul_le_mul_of_nonpos_left hx hn)
  rw [density_exp _ _ _ _ hy.1,density_exp _ _ _ _ hy.1,
    abs_mul,abs_mul,abs_pow,abs_of_pos (zpow_pos hy.1 p),abs_of_pos (Real.exp_pos _)]
  have ht : |rate-qScale B/y| ≤ qScale B/y := by
    rw [abs_of_nonpos hn]
    linarith only [rate_range.1]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht j)
    (zpow_pos hy.1 _).le) he (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg ((abs_nonneg _).trans ht) _) (zpow_pos hy.1 _).le)).trans
  rw [div_pow,zpow_sub₀ hy.1.ne',zpow_natCast,pow_zero]
  exact le_of_eq (by ring)

theorem wJ_bound (hb : B.correct) (p : ℤ) (j : ℕ) (hs : 0 < s) (hx : s ≤ x) :
    |wJ B p j x| ≤ qScale B^j * wJ B (p-j) 0 s := by
  obtain ⟨hu,hu'⟩ := density_int hb p j (hs.trans_le hx)
  obtain ⟨hv,hv'⟩ := density_int hb (p-j) 0 hs
  rw [← hu',← hv',← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hu.abs (hv.const_mul _)
    (small_pos.mono (fun _ hy => density_bound hb p j hx hy)))

end Laplace

open Laplace

def lapJet (B : Bulk ℝ) (b : Bool) (j : ℕ) (s : ℝ) :=
  a₀ B*wJ B (pA b) j s - c₀ B*wJ B (pC b) j s

variable {B : Bulk ℝ} {s x : ℝ}

theorem lapJet_zero (_hb : B.correct) (b : Bool) (_hs : 0 < s) :
    lapJet B b 0 s = mainLap B b s := by
  cases b <;> simp only [lapJet,wJ,mainLap,sign,ljPart,Bool.false_eq_true,if_false,if_true,
    Nat.cast_zero,sub_zero,pow_zero] <;> ring

theorem lapJet_diff (hb : B.correct) (b : Bool) (j : ℕ) (hs : 0 < s) :
    HasDerivAt (lapJet B b j) (lapJet B b (j+1) s) s :=
  ((wJ_diff hb _ j hs).const_mul _).fun_sub ((wJ_diff hb _ j hs).const_mul _)

def lapMajorant (B : Bulk ℝ) (b : Bool) (j : ℕ) (s : ℝ) :=
  qScale B^j * Real.exp ((rate-qScale B)*s) *
    (a₀ B*M (pA b-j) (qScale B*s) + c₀ B*M (pC b-j) (qScale B*s))

theorem lapJet_le (hb : B.correct) (b : Bool) (j : ℕ) (hs : 0 < s) (hx : s ≤ x) :
    |lapJet B b j x| ≤ lapMajorant B b j s := by
  obtain ⟨_,_,ha,hc,_⟩ := scale_bounds hb
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (ha.trans_le hc)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (wJ_bound hb (pA b) j hs hx) ha.le)
    (mul_le_mul_of_nonneg_left (wJ_bound hb (pC b) j hs hx) (ha.le.trans hc))).trans
  rw [wJ_zero,wJ_zero,lapMajorant]
  exact le_of_eq (by ring)

end Interpolation

end PlanarLJ.Spectral
