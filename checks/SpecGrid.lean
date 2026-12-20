import SpecNodes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def marks : List ℕ := [0,1,3,4,7,9,12,13,16,19,21,25,27,28,31]

/-- A nearest marked integer to the midpoint of the half-unit strip.
Ties at the left end go right and ties at the right end go left. -/
def pick (j : ℕ) : ℕ :=
  if j < 1 then 0 else if j < 4 then 1 else if j < 7 then 3 else
  if j < 11 then 4 else if j < 16 then 7 else if j < 21 then 9 else
  if j < 25 then 12 else if j < 29 then 13 else if j < 35 then 16 else
  if j < 40 then 19 else if j < 46 then 21 else if j < 52 then 25 else
  if j < 55 then 27 else if j < 59 then 28 else if j < 67 then 31 else 36

def turn (j a : ℕ) := if 2*a ≤ j then j-2*a else j+72-2*a
def gap (j a : ℕ) := min (turn j a) (71-turn j a)
def denom : ℕ := 3*3600^3
def num (j a : ℕ) :=
  let t := 157 * gap j a
  if a = pick j % 36 then denom / 6 else t * (6*3600^2 - t^2)
def floorNum (j : ℕ) : ℕ := if 29 ≤ j ∧ j < 46 then 17000 else 180
def raw (j : ℕ) := (marks.map (num j)).prod

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem grid_check : ∀ j : Fin 72,
    pick j ≤ 36 ∧ ((pick j:ℤ) % 36) ∈ residues ∧
    2*pick j ≤ j.val+5 ∧ j.val+1 ≤ 2*pick j+5 ∧
    (29 ≤ j.val → 16 ≤ pick j) ∧ (46 ≤ j.val → 25 ≤ pick j) ∧
    floorNum j * denom^30 ≤ 14365 * raw j ^ 2 := by
  decide +kernel

theorem cubic_sine {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ Real.sin x := by
  let g := fun t : ℝ => Real.sin t - (t-t^3/6)
  have hd (t : ℝ) : HasDerivAt g (Real.cos t - (1-t^2/2)) t := by
    have h := hasDerivAt_id' t
    convert (Real.hasDerivAt_sin t).sub (h.sub ((h.pow 3).div_const 6)) using 1
    ring
  have hm : MonotoneOn g (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      exact sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos
  have ht := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simpa [g,sub_nonneg] using ht

/-- Avoid division by the vanishing factor, even at the node itself. -/
theorem center_sine {x : ℝ} (h : |x| ≤ 5/2) :
    |x|/6 ≤ |2*Real.sin (Real.pi/36*x)| := by
  have h0 := abs_nonneg x
  have hπ := Real.pi_gt_d2
  let t := Real.pi/36*|x|
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : t ≤ 5/18 := by
    unfold t
    nlinarith [Real.pi_lt_four]
  have h2 : 3.14/36*|x| ≤ t :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  have h3 : t^3 ≤ (5/18)^2*t := by
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h1 2) ht]
  have he : |Real.sin (Real.pi/36*x)| = |Real.sin t| := by
    unfold t
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,mul_neg,Real.sin_neg,abs_neg]
  rw [abs_mul,he,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h0,h2,h3,cubic_sine ht,le_abs_self (Real.sin t)]

private theorem sin_interval {x y : ℝ} (h : 0 ≤ x) (h' : x ≤ y) (h'' : x ≤ Real.pi-y) :
    x-x^3/6 ≤ |Real.sin y| := by
  apply le_trans (cubic_sine h)
  refine le_trans ?_ (le_abs_self (Real.sin y))
  rcases le_total y (Real.pi/2) with h₁|h₁
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₁ h'
  · rw [← Real.sin_pi_sub y]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h''

private theorem strip_factor {j a : ℕ} (hj : j < 72) (ha : a < 36)
    {z : ℝ} (hl : j ≤ 2*z) (hu : 2*z ≤ j+1)
    (hn : a ≠ pick j % 36) :
    (num j a:ℝ) / denom ≤ |2*Real.sin (Real.pi/36*(z-a))| := by
  let d := gap j a
  have hturn : turn j a < 72 := by unfold turn; split <;> omega
  have hd : d ≤ turn j a := min_le_left _ _
  have hd' : d ≤ 71-turn j a := min_le_right _ _
  have h₁ : (d:ℝ) ≤ turn j a := by exact_mod_cast hd
  have h₂ : (d:ℝ)+(turn j a:ℝ) ≤ 71 := by exact_mod_cast (by omega : d + turn j a ≤ 71)
  let y := if 2*a ≤ j then z-a else z-a+36
  have hy : d ≤ 2*y ∧ (d:ℝ) ≤ 72-2*y ∧ |Real.sin (Real.pi/36*y)| =
      |Real.sin (Real.pi/36*(z-a))| := by
    unfold y
    by_cases h : 2*a ≤ j
    · rw [if_pos h]
      simp only [turn,if_pos h,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂
      exact ⟨by linarith,by linarith,rfl⟩
    · rw [if_neg h]
      simp only [turn,if_neg h,Nat.cast_sub (by omega : 2*a ≤ j+72),Nat.cast_mul,
        Nat.cast_add,Nat.cast_ofNat] at h₁ h₂
      refine ⟨by linarith,by linarith,?_⟩
      rw [show Real.pi/36*(z-a+36) = Real.pi/36*(z-a)+Real.pi by ring,Real.sin_add_pi,abs_neg]
  have hm : 157*(d:ℝ)/3600 ≤ Real.pi/72*d := by
    nlinarith [Real.pi_gt_d2,show 0 ≤ (d:ℝ) by positivity]
  have hh := sin_interval (show 0 ≤ 157*(d:ℝ)/3600 by positivity)
    (show 157*(d:ℝ)/3600 ≤ Real.pi/36*y by
      linarith only [hm,mul_le_mul_of_nonneg_left hy.1 Real.pi_pos.le])
    (by linarith only [hm,mul_le_mul_of_nonneg_left hy.2.1 Real.pi_pos.le])
  have ht : (157*d)^2 ≤ 6*3600^2 := by
    have he : d ≤ 36 := by omega
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 157 he) 2).trans (by decide)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← hy.2.2]
  unfold num denom
  simp only [if_neg hn,show gap j a = d from rfl,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_ofNat,
    Nat.cast_pow]
  linarith only [hh]

theorem factor {j : ℕ} (hj : j < 72) {a : ℕ} (ha : a < 36)
    {z : ℝ} (hl : j ≤ 2*z) (hu : 2*z ≤ j+1) :
    (num j a:ℝ) / denom * (if a = pick j % 36 then |z-pick j| else 1) ≤
      |2*Real.sin (Real.pi/36*(z-a))| := by
  by_cases hn : a = pick j % 36
  · obtain ⟨h₀,_,h₁,h₂,_⟩ := grid_check ⟨j,hj⟩
    change pick j ≤ 36 at h₀
    have hp : (2:ℝ)*pick j ≤ j+1+4 := by
      have h : 2*pick j ≤ j+5 := h₁
      have h' : (2:ℝ)*pick j ≤ j+5 := by exact_mod_cast h
      linarith
    have hp' : (j:ℝ)+1 ≤ 2*pick j+5 := by exact_mod_cast (show j+1 ≤ 2*pick j+5 from h₂)
    have hh := center_sine (show |z-pick j| ≤ 5/2 by rw [abs_le]; constructor <;> linarith)
    have he : |2*Real.sin (Real.pi/36*(z-pick j))| = |2*Real.sin (Real.pi/36*(z-a))| := by
      rcases lt_or_eq_of_le h₀ with h|h
      · rw [hn,Nat.mod_eq_of_lt h]
      · rw [show a = 0 by omega,h]
        norm_num
        rw [show Real.pi/36*(z-36) = Real.pi/36*z-Real.pi by ring,Real.sin_sub_pi,
          abs_neg]
    rw [if_pos hn,show num j a = denom / 6 from if_pos hn,← he]
    norm_num [denom] at hh ⊢
    linarith only [hh]
  · rw [if_neg hn,mul_one]
    exact strip_factor hj ha hl hu hn

end PlanarLJ.Spectral
