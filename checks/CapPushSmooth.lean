import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import CapPushPolar
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ContDiff

/-- It suffices to identify the distributional limit on unweighted
smooth tests. The local cutoffs need not be smooth. -/
def Tests (R : ℕ → Drawing) (Y : ℕ → Layer) (V : Measure Pt) (p : Pt → ℂ) : Prop :=
  ∀ F : Pt → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
    Tendsto (fun j => (R j).pairing (Y j) F) atTop (𝓝 (∫ x, testPair (F x) (p x) ∂V))

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Drawing} {V : Measure Pt} [IsFiniteMeasure V] {p : Pt → ℂ}

private theorem smooth {F : Pt → ℂ} (hc : Continuous F) (hk : HasCompactSupport F)
    {t : ℝ} (ht : 0 < t) :
    ∃ G : Pt → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ ∀ x, ‖F x-G x‖ ≤ t := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hc) t ht
  obtain ⟨G,hg,hu⟩ := hc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hd
  refine ⟨G,hg,?_,fun x => ?_⟩
  · have hs : IsCompact (tsupport F) := hk
    apply HasCompactSupport.of_support_subset_isCompact (hs.cthickening (r := δ))
    intro x hx
    by_contra h
    have he (y : Pt) (hy : y ∈ Metric.ball x δ) : F y = 0 := by
      by_contra hn
      exact h (Metric.mem_cthickening_of_dist_le x y δ _ (subset_tsupport F hn)
        ((dist_comm _ _).trans_le (Metric.mem_ball.mp hy).le))
    have hx0 := he x (Metric.mem_ball_self hd)
    have hz := hu x 0 (by intro y hy; rw [he y hy,hx0,dist_self])
    exact hx ((dist_le_zero.mp hz).trans hx0)
  rw [← dist_eq_norm,dist_comm]
  exact hu x _ (fun _ hy => (hδ (Metric.mem_ball.mp hy)).le)

theorem testPair_sub (u v w : ℂ) : testPair (u-v) w = testPair u w-testPair v w := by
  simp only [testPair,Complex.sub_re,Complex.sub_im]
  ring

theorem Drawing.pairing_sub (R : Drawing) (Z : Layer) (F G : Pt → ℂ) :
    R.pairing Z F - R.pairing Z G = R.pairing Z (F-G) := by
  simp only [Drawing.pairing,Pi.sub_apply,testPair_sub,Finset.sum_sub_distrib,mul_sub]

private theorem pair_close (hp : Polar V p) {F G : Pt → ℂ} (hc : Continuous F)
    (hk : HasCompactSupport F) (hg : Continuous G) (hl : HasCompactSupport G)
    {ρ : ℝ} (hu : ∀ x, ‖F x-G x‖ ≤ ρ) :
    dist (∫ x, testPair (G x) (p x) ∂V) (∫ x, testPair (F x) (p x) ∂V) ≤
      ρ * V.real Set.univ := by
  rw [dist_comm,dist_eq_norm,← integral_sub (hp.pair_integrable hc hk) (hp.pair_integrable hg hl)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hp.unit] with x hx
  rw [← testPair_sub,Real.norm_eq_abs]
  exact (pair_le _ _).trans (by rw [hx,mul_one]; exact hu _)

/-- Extend smooth test convergence, using the actual finite sum of
the piece prices as a uniform bound on the discrete functionals. -/
theorem Tests.continuous (H : Ready R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hp : Polar V p) (hw : Tests R Y V p)
    {F : Pt → ℂ} (hc : Continuous F) (hk : HasCompactSupport F) :
    Tendsto (fun j => (R j).pairing (Y j) F) atTop (𝓝 (∫ x, testPair (F x) (p x) ∂V)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let C := 52/9*(|e|+1) + V.real Set.univ
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) measureReal_nonneg
  let ρ := δ/2/C
  have hρ : 0 < ρ := by unfold ρ; positivity
  have he : ρ*C = δ/2 := div_mul_cancel₀ _ hC.ne'
  obtain ⟨G,hg,hl,hu⟩ := smooth hc hk hρ
  have hm' := pair_close hp hc hk hg.continuous hl hu
  filter_upwards [H,hy.control,hy.energy 1 zero_lt_one,
    Metric.tendsto_nhds.mp (hw G hg hl) (δ/2) (by positivity)] with j hj hs ht hG
  have ht' := ht.trans (add_le_add (le_abs_self _) le_rfl)
  have hj' : dist ((R j).pairing (Y j) F) ((R j).pairing (Y j) G) ≤
      ρ*(52/9)*(|e|+1) := by
    rw [Real.dist_eq,Drawing.pairing_sub]
    exact (Drawing.pairing_bound (F:=F-G) hj hb hm hs.2.1 hρ.le (fun _ _ => hu _)).trans
      (mul_le_mul_of_nonneg_left ht' (by positivity))
  apply lt_of_le_of_lt (dist_triangle _ ((R j).pairing (Y j) G) _)
  apply lt_of_le_of_lt (add_le_add hj' (dist_triangle _ (∫ x, testPair (G x) (p x) ∂V) _))
  unfold C at he
  linarith only [he,hG,hm']

end PlanarLJ.Cap.Push
