import CapKnotCut
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

def shade (s : Bool) (x : ℝ) :=
  if s then Real.smoothTransition x else 1 - Real.smoothTransition x

def side (s : Bool) (u : Pt) (t : ℝ) := if s then above u t else below u t

def gate (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) (p : Pt) :=
  shade s (n * (dot u p - t))

def facing (s : Bool) (u v : Pt) := if s then 0 ≤ dot u v else dot u v ≤ 0

variable {s : Bool}

theorem side_meas (s : Bool) (u : Pt) (t : ℝ) : MeasurableSet (side s u t) := by
  cases s
  · exact below_meas u t
  exact above_meas u t

theorem shade_smooth (s : Bool) : ContDiff ℝ ∞ (shade s) := by
  cases s
  · exact contDiff_const.sub Real.smoothTransition.contDiff
  exact Real.smoothTransition.contDiff

theorem gate_smooth (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (gate s u t n) := by
  apply (shade_smooth s).comp
  unfold dot
  fun_prop

theorem gate_range (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) (p : Pt) :
    gate s u t n p ∈ Set.Icc (0:ℝ) 1 := by
  cases s
  · exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem gate_eventual (s : Bool) (u : Pt) (t : ℝ) (w : Pt → ℝ) (p : Pt) :
    ∀ᶠ n in atTop, w p * gate s u t n p = (side s u t).indicator w p := by
  rcases lt_or_ge t (dot u p) with h|h
  · have hd := sub_pos.mpr h
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(dot u p-t)))] with n hn
    have hg := Real.smoothTransition.one_of_one_le ((div_le_iff₀ hd).mp hn)
    cases s <;> simp [gate,shade,hg,side,below,above,h]
  apply Eventually.of_forall
  intro n
  have hg := Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) (sub_nonpos.mpr h))
  cases s <;> simp [gate,shade,hg,side,below,above,h.not_gt]

theorem gate_norm (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) (w : Pt → ℝ) (p : Pt) :
    ‖w p * gate s u t n p‖ ≤ ‖w p‖ := by
  have hh := gate_range s u t n p
  rw [norm_mul,Real.norm_of_nonneg hh.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hh.2

theorem gate_limit {μ : Measure Pt} (hw : Integrable w μ) (s : Bool) (u : Pt) (t : ℝ) :
    Tendsto (fun n => ∫ p, w p * gate s u t n p ∂μ) atTop
      (𝓝 (∫ p in side s u t, w p ∂μ)) := by
  rw [← integral_indicator (side_meas s u t)]
  exact tendsto_integral_of_dominated_convergence (fun p => ‖w p‖)
    (fun n => hw.aestronglyMeasurable.mul (gate_smooth s u t n).continuous.aestronglyMeasurable)
    hw.norm (fun n => Eventually.of_forall (gate_norm s u t n w))
    (Eventually.of_forall fun p => tendsto_const_nhds.congr' ((gate_eventual s u t w p).mono fun _ h => h.symm))

theorem gate_test (hw : Test w) (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) :
    Test (fun p => w p * gate s u t n p) :=
  ⟨hw.smooth.mul (gate_smooth s u t n),hw.cpt.mul_right⟩

theorem gate_deriv (s : Bool) (u : Pt) (t : ℝ) (n : ℕ) (p v : Pt) :
    ∃ d, HasDerivAt (fun z : ℝ => gate s u t n (p + z • v)) d 0 ∧
      (facing s u v → 0 ≤ d) := by
  let A := (n:ℝ) * (dot u p - t)
  let B := (n:ℝ) * dot u v
  have he (z : ℝ) : gate s u t n (p + z • v) = shade s (A + B*z) := by
    unfold gate A B
    congr 1
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  refine ⟨deriv (shade s) A * B,?_,?_⟩
  · have hl : HasDerivAt (fun z : ℝ => A+B*z) B 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul B).const_add A
    have hh := (((shade_smooth s).differentiable (by simp) _).hasDerivAt.comp (0:ℝ) hl)
    simp_rw [he]
    simpa only [Function.comp_def,mul_zero,add_zero] using hh
  intro hv
  cases s
  · have hm : Antitone (shade false) := fun _ _ h =>
      sub_le_sub_left (Real.smoothTransition.monotone h) _
    exact mul_nonneg_of_nonpos_of_nonpos hm.deriv_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hv)
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
    (mul_nonneg (Nat.cast_nonneg _) hv)

end PlanarLJ.Cap.Knothe
