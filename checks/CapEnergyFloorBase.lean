import CapCountPaid
import CapPush
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical
open Push Trace

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}

namespace Energy

theorem one (Z : Layer) (B : Bulk ℝ) :
    Z.testEnergy B (fun _ => 1) = Z.ε * delta B Z.X := by
  unfold Layer.testEnergy delta energy
  simp only [one_mul,div_eq_mul_inv,mul_comm (vsum _ _) ((2:ℝ)⁻¹)]
  rw [sumSub,sumConst,sum_mul]

theorem square_floor (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (χ : Cut) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, -δ ≤ (Y j).testEnergy B (fun x => χ.f x^2) := by
  have hh : 0 < δ/2 := by positivity
  filter_upwards [paid hy hb hm χ _ hh,
    row_vanish (J := J) hb (cubic_vanish hy) χ hh] with j ht hr
  have hc : 0 ≤ count (Y j) (fun x => χ.f x^2) :=
    mul_nonneg (Y j).pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold Layer.rest at ht
  linarith only [ht,hr,mul_nonneg gamma_pos.le hc]

/-- Adding a positive constant before taking the square root gives
a Lipschitz test even at zeros of the initial cutoff. -/
def lift (χ : Cut) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : Cut where
  f x := √((χ.f x+a)/2)
  L := χ.L / √(a/2)
  nonneg := div_nonneg χ.nonneg (Real.sqrt_nonneg _)
  range x := ⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by linarith only [(χ.range x).2,ha']⟩⟩
  lip x y := by
    have h₁ : 0 ≤ (χ.f x + a)/2 := div_nonneg (add_nonneg (χ.range x).1 ha.le) (by norm_num)
    have h₂ : 0 ≤ (χ.f y + a)/2 := div_nonneg (add_nonneg (χ.range y).1 ha.le) (by norm_num)
    have h₃ : √(a/2) ≤ √((χ.f x+a)/2) + √((χ.f y+a)/2) :=
      (Real.sqrt_le_sqrt (by linarith only [(χ.range x).1] : a/2 ≤ (χ.f x+a)/2)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_mul,← sq_sub_sq,Real.sq_sqrt h₁,Real.sq_sqrt h₂,← sub_div,
      add_sub_add_right_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (half_le_self (abs_nonneg _)).trans (χ.lip x y)

theorem lift_value (Z : Layer) (B : Bulk ℝ) (χ : Cut) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    2 * Z.testEnergy B (fun x => (lift χ ha ha').f x^2) =
      Z.testEnergy B χ.f + a * Z.testEnergy B (fun _ => 1) := by
  unfold Layer.testEnergy
  rw [mul_left_comm 2,mul_left_comm a,← mul_add]
  apply congrArg (Z.ε * ·)
  rw [← sum_mul Z.X 2,← sum_mul Z.X a,← sum_add]
  apply vsumCongr
  intro x _
  have h : 0 ≤ (χ.f (Z.point x)+a)/2 :=
    div_nonneg (add_nonneg (χ.range _).1 ha.le) (by norm_num)
  simp only [lift,Real.sq_sqrt h]
  ring

theorem nonneg (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) (χ : Cut)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ j in atTop, -δ ≤ (Y j).testEnergy B χ.f := by
  let a := min 1 (δ/2 / (|e|+1))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have hh : a * (|e|+1) ≤ δ/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [square_floor hy hb hm (lift χ ha ha') (show 0 < δ/4 by positivity),
    hy.energy 1 zero_lt_one] with j hj he
  have hu : (Y j).testEnergy B (fun _ => 1) ≤ |e|+1 := by
    rw [one]
    exact he.trans (add_le_add (le_abs_self _) le_rfl)
  linarith only [hj,lift_value (Y j) B χ ha ha',
    (mul_le_mul_of_nonneg_left hu ha.le).trans hh]

def leftover (ψ χ : Cut) : Cut where
  f x := max (ψ.f x ^ 2 - χ.f x) 0
  L := 2*ψ.L + χ.L
  nonneg := add_nonneg (mul_nonneg (by norm_num) ψ.nonneg) χ.nonneg
  range x := ⟨le_max_right _ _,max_le (by
    have h := mul_le_mul_of_nonneg_left (ψ.range x).2 (ψ.range x).1
    linarith only [h,(ψ.range x).2,(χ.range x).1]) zero_le_one⟩
  lip x y := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_comm,add_mul]
    exact (abs_sub _ _).trans (add_le_add (test_lip ψ x y) (χ.lip x y))

theorem compare (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) (ψ χ : Cut)
    (hle : ∀ᶠ j in atTop, ∀ x ∈ (Y j).X, χ.f ((Y j).point x) ≤ ψ.f ((Y j).point x)^2)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, (Y j).testEnergy B χ.f ≤ (Y j).testEnergy B (fun x => ψ.f x^2) + δ := by
  filter_upwards [nonneg hy hb hm (leftover ψ χ) hd,hle] with j hj h
  have he : (Y j).testEnergy B (leftover ψ χ).f =
      (Y j).testEnergy B (fun x => ψ.f x^2) - (Y j).testEnergy B χ.f := by
    unfold Layer.testEnergy
    rw [← mul_sub,← sumSub]
    apply congrArg ((Y j).ε * ·)
    apply vsumCongr
    intro x hx
    simp only [leftover,max_eq_left (sub_nonneg.mpr (h x hx)),sub_mul]
  linarith only [hj,he]

end Energy

end PlanarLJ.Cap.Count
