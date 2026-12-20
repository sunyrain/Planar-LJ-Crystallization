import InterpVariation
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def lineFactor (a : ℝ) (e : Bool) (j : ℤ) (u : ℝ) :=
  let t := gridFreq j
  shifted a j * (if e then phi t else (phi t)^2 * (1-(u:ℂ))) * phase (t*u) (-a)

theorem phase_unit (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase,phi,Complex.norm_exp]

theorem phi_unit (j : ℤ) : ‖phi (gridFreq j)‖ = Real.pi/18*j.natAbs := by
  rw [phi,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos Real.pi_pos,abs_grid]
  ring

theorem shape_nonneg (e : Bool) (n : ℕ) {u : ℝ} (hu : u ≤ 1) : 0 ≤ shape e n u := by
  have h := sub_nonneg.mpr hu
  cases e <;> simp only [shape,Bool.false_eq_true,if_false,if_true] <;> positivity

theorem factor_norm (a : ℝ) (e : Bool) (j : ℤ) {u : ℝ} (hu : u ≤ 1) :
    ‖lineFactor a e j u‖ = ‖coeff j‖ * shape e j.natAbs u := by
  have ho : ‖1-(u:ℂ)‖ = 1-u := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hu)]
  cases e <;> simp only [lineFactor,shape,shifted,Bool.false_eq_true,if_false,if_true,norm_mul,
    phase_unit,mul_one,norm_pow,phi_unit,ho]

variable {ι : Type} {R : Rows ι} {β : ℝ} {j : ℤ} {a : ℝ} {e : Bool} {cost : ℕ → ℝ}

def Rows.covers (R : Rows ι) (β : ℝ) (cost : ℕ → ℝ) : Prop :=
  ∀ l : ℕ, l < 15 → ∀ t : ℝ, |gridFreq l| ≤ |t| ∧ |t| ≤ |gridFreq (l+1:ℕ)| →
    Column (R.atFreq β 0.34 t) (cost l)

def Rows.slice (R : Rows ι) (β a : ℝ) (e : Bool) (j : ℤ) (i : ι × Bool) (u : ℝ) :=
  lineFactor a e j u * R.atFreq β 0.34 (gridFreq j*u) i

theorem Rows.slice_cont (R : Rows ι) (hb : 0 < β) (a : ℝ) (e : Bool) (j : ℤ) (i : ι × Bool) :
    Continuous (R.slice β a e j i) := by
  have hc := dual_cont (R.node i.1) R.weight i.2 hb (by norm_num : (0:ℝ) < 0.34)
  apply Continuous.mul
  · unfold lineFactor
    cases e <;> simp only [Bool.false_eq_true,if_false,if_true,phase,phi] <;> fun_prop
  simp only [atFreq,read]
  by_cases hi : R.onGrid i.1
  · simp only [if_pos hi]
    exact hc.comp (continuous_const.mul continuous_id)
  simp only [if_neg hi]
  exact continuous_const

theorem Rows.slice_price (h : R.covers β cost) (hj : j ∈ modes)
    {M : ℝ} (hm : ‖coeff j‖ ≤ M) {l : ℕ} (hl : l < j.natAbs)
    {u : ℝ} (hu : u ∈ Set.Icc (cut j.natAbs l) (cut j.natAbs (l+1))) :
    Column (fun i => R.slice β a e j i u) (M * shape e j.natAbs u * cost l) := by
  obtain ⟨hx,ht⟩ := in_band hl hu
  have hc := h l (hl.trans_le (mode_range hj)) _ ht
  apply (hc.scale (lineFactor a e j u)).mono
  rw [factor_norm _ _ _ hx.2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (shape_nonneg _ _ hx.2)) hc.nonneg

theorem Rows.slice_bound (hb : 0 < β) (h : R.covers β cost) (hj : j ∈ modes)
    {M : ℝ} (hm : ‖coeff j‖ ≤ M) :
    Column (fun i => ∫ u, R.slice β a e j i u ∂smallMeasure) (M * variation e j.natAbs cost) := by
  by_cases hj' : j = 0
  · subst j
    intro s
    cases e <;> simp [slice,lineFactor,phi,gridFreq,variation]
  intro s
  apply (Finset.sum_le_sum (fun i _ => norm_integral_le_integral_norm (R.slice β a e j i))).trans
  have hc (i : ι × Bool) := (R.slice_cont hb a e j i).norm
  rw [← integral_finset_sum (μ := smallMeasure) s (f := fun i u => ‖R.slice β a e j i u‖)
    (fun i _ => (hc i).integrableOn_Ioc)]
  refine variation_bound (continuous_finset_sum _ (fun i _ => hc i)) e (by omega) M cost ?_
  exact fun l hl u hu => Rows.slice_price h hj hm hl hu s

theorem Rows.line_budget (hb : 0 < β) (h : R.covers β cost)
    {M : ℤ → ℝ} (hm : ∀ j ∈ modes, ‖coeff j‖ ≤ M j) (a : ℝ) (e : Bool) :
    Budget (R.read fun n d => lineCol n R.weight d β a e)
      (∑ j : Mode, M j * variation e (j.val.natAbs) cost) := by
  have hh (j : Mode) := Rows.slice_bound (a := a) (e := e) hb h j.2 (hm j j.2)
  have he : (R.read fun n d => lineCol n R.weight d β a e) =
      (fun i => (∑ j : Mode, ∫ u, R.slice β a e j i u ∂smallMeasure).re) := by
    funext i
    by_cases hi : R.onGrid i.1 <;>
      simp [slice,lineFactor,atFreq,read,lineCol,lineDensity,hi]
  rw [he]
  exact (Column.total hh).re

end Interpolation

end PlanarLJ.Spectral
