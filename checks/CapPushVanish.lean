import CapPushSite
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Drawing}

/-- Only the eventually confined layers are used. -/
def Ready (R : ℕ → Drawing) (Y : ℕ → Layer) : Prop :=
  ∀ᶠ j in atTop, (R j).Valid (Y j).X

theorem Ready.excess_nonneg (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) : ∀ᶠ j in atTop, 0 ≤ delta B (Y j).X := by
  filter_upwards [H,hy.control] with j hj hc
  exact (Finset.sum_nonneg (fun i _ => Piece.mass_nonneg (hj.shape i))).trans
    (Drawing.total_le hj hb hm (Y j).sep.1 hc.2.1)

theorem Ready.excess_vanish (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) :
    Tendsto (fun j => (Y j).ε^2 * delta B (Y j).X) atTop (𝓝 0) := by
  have ht := hy.mesh.mul_const (e+1)
  rw [zero_mul] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [H.excess_nonneg hy hb hm] with j hj
    exact mul_nonneg (sq_nonneg _) hj
  filter_upwards [hy.energy 1 zero_lt_one] with j hj
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (Y j).pos.le

theorem layer_scale (hy : Confined B h Y e) :
    ∀ᶠ j in atTop, (Y j).ε^2*((Y j).X.length:ℝ) ≤ 1 := by
  filter_upwards [hy.control] with j hj
  have hn := hj.2.2.1
  have hp : 0 < (h j:ℝ) := by
    by_contra! h'
    have he := le_antisymm h' (Nat.cast_nonneg _)
    have heps := (Y j).pos
    rw [hj.1,he,Real.sqrt_zero,div_zero] at heps
    exact lt_irrefl _ heps
  refine (mul_le_mul_of_nonneg_left (show ((Y j).X.length:ℝ) ≤ (h j:ℝ) by exact_mod_cast hn)
    (sq_nonneg _)).trans_eq ?_
  rw [hj.1,div_pow,one_pow,Real.sq_sqrt hp.le,one_div,inv_mul_cancel₀ hp.ne']

/-- The moment estimate applies to any real sequence with ε q bounded
above and q nonnegative, including triangle and edge costs separately. -/
theorem moment_vanish (hy : Confined B h Y e) {q : ℕ → ℝ}
    (hq : ∀ᶠ j in atTop, 0 ≤ q j)
    (ht : Tendsto (fun j => (Y j).ε^2*q j) atTop (𝓝 0)) :
    Tendsto (fun j => (Y j).ε^2 * √(2*((Y j).X.length:ℝ)*q j)) atTop (𝓝 0) := by
  have hu := (ht.const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with j
    exact mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  filter_upwards [layer_scale hy,hq] with j hj hp
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*((Y j).X.length:ℝ)*q j)]
  linarith only [mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg (Y j).ε) hp)]

theorem Ready.allowance_vanish (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (χ : Cut) :
    Tendsto (fun j => Drawing.allowance B (Y j) χ) atTop (𝓝 0) := by
  have ht := H.excess_vanish hy hb hm
  have hu := (ht.add (moment_vanish hy (H.excess_nonneg hy hb hm) ht)).const_mul (2000*χ.L)
  rw [add_zero,mul_zero] at hu
  exact hu.congr (fun j => by simp only [Drawing.allowance]; ring)

/-- Absolute error in the signed redistribution of graph charges. -/
theorem Ready.transport_vanish (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (χ : Cut) :
    Tendsto (fun j => (R j).transport (Y j) χ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [H,hy.control,(H.allowance_vanish hy hb hm χ).eventually_lt_const hd]
    with j hj hc ha
  rw [Real.dist_eq,sub_zero]
  exact (Drawing.transport_bound hj hb hm hc.2.1 χ).trans_lt ha

/-- Actual site masses satisfy the assigned non-kernel liminf test. -/
theorem Ready.assigned (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (χ : Cut) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ j in atTop, act (Y j) χ ((R j).siteMass (Y j)) ≤ (Y j).rest J χ + δ := by
  have hh : 0 < δ/2 := by positivity
  filter_upwards [H,hy.assigned hb hm χ hh,(H.transport_vanish hy hb hm χ).eventually_lt_const hh]
    with j hj hc ht
  rw [Drawing.mass_eq hj]
  linarith only [Drawing.move_le hj.counts χ,hc _ hj.extend,ht]

end PlanarLJ.Cap.Push
