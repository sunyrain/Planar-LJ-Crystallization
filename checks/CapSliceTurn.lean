import CapSliceTilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {M s t : ℝ}
local notation "k" => Real.sqrt 3

/-- A common coordinate bound in all rotated frames. -/
structure Bound (K : Set Pt) (M : ℝ) : Prop where
  pos : 0 < M
  coord : ∀ t, ∀ p ∈ moving K t, |p.1| ≤ M ∧ |p.2| ≤ M

theorem Hex.bound (h : Hex K) : ∃ M : ℝ, Bound K M := by
  let f := fun p : Pt => Real.sqrt (norm2 p)
  have hc : Continuous f := by unfold f norm2 dot; fun_prop
  obtain ⟨x,_,hh⟩ := h.compact.exists_isMaxOn (nonempty h.positive) hc.continuousOn
  refine ⟨f x + 1,by
    constructor
    · unfold f; positivity
    intro t p hp
    obtain ⟨q,hq,rfl⟩ := hp
    have hn : Real.sqrt (norm2 (rot (spinAt t) q)) ≤ f x+1 := by
      rw [normRot,show norm2 (spinAt t) = 1 from spin_unit _,one_mul]
      exact (hh hq).trans (le_add_of_nonneg_right one_pos.le)
    constructor <;> apply le_trans _ hn <;>
      apply (Real.le_sqrt (abs_nonneg _) (Rim.norm_pos _)).mpr <;>
      rw [sq_abs] <;> unfold norm2 dot <;> nlinarith⟩

private theorem cos_gap (v : ℝ) : |Real.cos v - 1| ≤ |v| := by
  have he : Real.cos v - 1 = -(2 * Real.sin (v/2)^2) := by
    have hh := Real.cos_two_mul (v/2)
    rw [show 2*(v/2) = v by ring] at hh
    linarith only [hh,Real.sin_sq_add_cos_sq (v/2)]
  rw [he,abs_neg,abs_of_nonneg (by positivity),← sq_abs,sq]
  have hm := mul_le_mul (show |Real.sin (v/2)| ≤ 1 from Real.abs_sin_le_one _)
    (Real.abs_sin_le_abs (x:=v/2)) (abs_nonneg _) zero_le_one
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hm
  linarith only [hm]

theorem turn_dist (v : ℝ) {p : Pt} (hp : |p.1| ≤ M ∧ |p.2| ≤ M) :
    |(rot (spinAt v) p).1-p.1| ≤ 2*M*|v| ∧ |(rot (spinAt v) p).2-p.2| ≤ 2*M*|v| := by
  have h (a b : ℝ) (ha : |a| ≤ |v|) (hb : |b| ≤ M) :
      |a*b| ≤ |v| * M := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (abs_nonneg _)
  simp only [rot,spinAt]
  rw [show Real.cos v*p.1-Real.sin v*p.2-p.1 =
      (Real.cos v-1)*p.1-Real.sin v*p.2 by ring,
    show Real.sin v*p.1+Real.cos v*p.2-p.2 =
      Real.sin v*p.1+(Real.cos v-1)*p.2 by ring]
  constructor
  · apply (abs_sub _ _).trans
    linarith only [h _ _ (cos_gap v) hp.1,h _ _ Real.abs_sin_le_abs hp.2]
  apply (abs_add_le _ _).trans
  linarith only [h _ _ Real.abs_sin_le_abs hp.1,h _ _ (cos_gap v) hp.2]

namespace Bound

theorem reach_le (b : Bound K M) (h : Hex K) (t : ℝ) : reach (moving K t)/2 ≤ M :=
  (le_abs_self _).trans (b.coord _ _ (h.moved t).tip_up).2

theorem rows_zero (b : Bound K M) (h : Hex K) (t y : ℝ) (hy : M ≤ |y|) :
    rows K t y = 0 := by
  have hn := mt ((h.moved t).width_support (y:=y)).mp ((b.reach_le h t).trans hy).not_gt
  exact le_antisymm (not_lt.mp hn) (width_nonneg _ _)

def rate (M : ℝ) := (1+k)*(2*M)

theorem rate_pos (b : Bound K M) : 0 < rate M := by
  have hm := b.pos
  unfold rate
  positivity

private theorem one_side (b : Bound K M) (h : Hex K) (y t s : ℝ) :
    right (moving K t) y - right (moving K s) y ≤ rate M * |t-s| := by
  by_cases hy : reach (moving K t)/2 ≤ |y|
  · rw [(h.moved t).right_exterior hy]
    exact le_trans (sub_nonpos.mpr (base_le _ _))
      (mul_nonneg b.rate_pos.le (abs_nonneg _))
  let x := right (moving K t) y
  have hz : (x,y) ∈ moving K t := ((h.moved t).right_mem (le_of_not_ge hy)).1
  let p := rot (spinAt (s-t)) (x,y)
  have hp : p ∈ moving K s := moving_mem hz s
  have he : |p.1-x| ≤ 2*M*|s-t| ∧ |p.2-y| ≤ 2*M*|s-t| :=
    turn_dist _ (b.coord _ _ hz)
  have hx := (h.moved s).le_right (x:=p.1) (y:=p.2) hp
  have hw := (le_abs_self _).trans ((h.moved s).right_lip p.2 y)
  have hv := hw.trans (mul_le_mul_of_nonneg_left he.2 (Real.sqrt_nonneg _))
  rw [abs_sub_comm t s]
  unfold rate
  change x - _ ≤ _
  linarith only [hx,hv,(abs_le.mp he.1).1]

theorem right_turn (b : Bound K M) (h : Hex K) (y t s : ℝ) :
    |right (moving K t) y - right (moving K s) y| ≤ rate M * |t-s| := by
  have h₁ := b.one_side h y s t
  rw [abs_sub_comm s t] at h₁
  exact abs_sub_le_iff.mpr ⟨b.one_side h y t s,h₁⟩

theorem rows_turn (b : Bound K M) (h : Hex K) (y t s : ℝ) :
    |rows K t y - rows K s y| ≤ rate M * |t-s| := by
  simpa only [right,add_sub_add_left_eq_sub] using b.right_turn h y t s

end Bound
end PlanarLJ.Cap.Slice
