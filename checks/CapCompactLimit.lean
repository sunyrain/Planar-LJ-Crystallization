import CapCompactBound
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {K : Set Pt} {Z : ℕ → Pt → ℝ} {C : ℝ} {η : ℕ → ℝ}

theorem first_top : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.1

theorem second_top : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n,n)).mono fun _ h => h.2

theorem square_limit (h : ∀ n, Sample K (Z n)) (hw : ∀ n, Weak (Z n) C (η n))
    (he : Tendsto η atTop (𝓝 0))
    (hc : ∀ i x, _root_.CauchySeq (fun n => low i (Z n) x)) :
    Tendsto (fun p : ℕ × ℕ => squareError (Z p.1) (Z p.2)) atTop (𝓝 0) := by
  have hC : Tendsto (fun i => rate i K C 0) atTop (𝓝 0) := by
    simpa only [rate,zero_mul,mul_zero,add_zero] using
      (step_zero.mul_const (budget e₁ + budget e₂)).const_mul C
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => Eventually.of_forall fun _ => ha.trans_le
      (integral_nonneg fun _ => sq_nonneg _)
  intro r hr
  obtain ⟨i,hi⟩ := (hC.eventually (gt_mem_nhds
    (show (0:ℝ) < mass*r/4 from by have := mass_pos; positivity))).exists
  have hd : Tendsto (fun n => rate i K C (η n)) atTop (𝓝 (rate i K C 0)) :=
    tendsto_const_nhds.add (he.mul_const _)
  have ht := (((hd.comp first_top).add (hd.comp second_top)).add
    (low_limit h (hc i))).const_mul 2
  have hsmall : 2 * (rate i K C 0 + rate i K C 0 + 0) < mass*r := by
    change rate i K C 0 < mass*r/4 at hi
    linarith only [hi]
  filter_upwards [ht.eventually (gt_mem_nhds hsmall)] with p hp
  exact lt_of_mul_lt_mul_left ((square_bound (h p.1) (h p.2) (hw _) (hw _) i).trans_lt hp)
    mass_pos.le

theorem strong_limit (h : ∀ n, Sample K (Z n))
    (hs : Tendsto (fun p : ℕ × ℕ => squareError (Z p.1) (Z p.2)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => separation (Z p.1) (Z p.2)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha => Eventually.of_forall fun _ => ha.trans_le
      (integral_nonneg fun _ => abs_nonneg _)
  intro r hr
  let δ := r/(volume.real K + 1)
  have hd : 0 < δ := div_pos hr (by positivity)
  have hs' : 0 < δ*r - volume.real K * δ^2 := by
    have ht : (volume.real K+1)*δ = r := mul_div_cancel₀ _ (by positivity)
    linarith only [congrArg (fun v => v*δ) ht,sq_pos_of_pos hd]
  filter_upwards [hs.eventually (gt_mem_nhds hs')] with p hp
  change squareError (Z p.1) (Z p.2) < _ at hp
  exact lt_of_mul_lt_mul_left ((separation_small (h p.1) (h p.2) δ).trans_lt
    (by linarith only [hp])) hd.le

end Smooth

end PlanarLJ.Cap
