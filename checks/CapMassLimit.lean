import CapMass
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

open Push hiding asComplex

variable {X : Config ℝ} {N : ℕ} {p : Pt} {B : Bulk ℝ} {J : KernelData B}
  {h : ℕ → ℕ} {Y : ℕ → Layer} {z : Pt → Pt} {e : ℝ} {R : ℕ → Mesh}

def volumeOf (z : Pt → Pt) := ∫ x, ‖asComplex (z x)‖

theorem area_label (hw : Wide X) (N : ℕ) (p : Pt) :
    volumeOf (label Real.sqrt N p X) = (∑ t ∈ triples X, twiceArea t)/(2*(N:ℝ)) := by
  let φ := fun a => ‖asComplex a‖
  have h₀ : φ origin = 0 := norm_zero (E := ℂ)
  change (∫ x, φ (label Real.sqrt N p X x)) = _
  simp_rw [label_sum_map φ h₀ hw N p]
  rw [integral_finset_sum,Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro t ht
    have hg := (mem_triples.mp ht).1
    have hu : φ (sixth (csub t.2.1 t.1)) = 1 := by
      unfold φ
      have hr := unitSixth (squarePos t.2.1 t.1 (leftNeq hg.2.2.2.1).symm)
      have ha : ‖asComplex (sixth (csub t.2.1 t.1))‖^2 = 1 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        exact hr
      nlinarith only [ha,norm_nonneg (asComplex (sixth (csub t.2.1 t.1)))]
    rw [integral_indicator_const _ (openFace_measurable _ _ _ _ _),smul_eq_mul,
      openFace_area_eq hg,hu,mul_one]
    rfl
  intro t _
  exact (integrable_indicator_iff (openFace_measurable _ _ _ _ _)).mpr
    (integrableOn_const (openFace_finite _ _ _ _ _))

private theorem integrable_complex (hz : Integrable z) :
    Integrable (fun x => asComplex (z x)) := by
  have he : (fun x => asComplex (z x)) =
      (fun x => ((z x).1:ℂ)) + (fun x => ((z x).2:ℂ)*Complex.I) := by
    funext x
    exact (Complex.re_add_im (asComplex (z x))).symm
  rw [he]
  exact hz.fst.ofReal.add (hz.snd.ofReal.mul_const _)

theorem Converges.volume (hc : Converges (tags h Y) z) :
    Tendsto (fun j => volumeOf (tags h Y j)) atTop (𝓝 (volumeOf z)) := by
  refine Metric.tendsto_nhds.mpr (fun δ hδ => ?_)
  filter_upwards [hc.integral.eventually_lt_const hδ] with j hj
  have ht : Integrable (fun x => asComplex (tags h Y j x)) :=
    integrable_complex ((tag_integrable _ _ _ Prod.fst rfl
      (fun a => Complex.abs_re_le_norm (asComplex a))).prodMk
      (tag_integrable _ _ _ Prod.snd rfl (fun a => Complex.abs_im_le_norm (asComplex a))))
  have hz := integrable_complex hc.regular
  rw [Real.dist_eq,volumeOf,volumeOf,← integral_sub ht.norm hz.norm]
  exact lt_of_le_of_lt ((abs_integral_le_integral_abs).trans
    (integral_mono (ht.norm.sub hz.norm).abs (ht.sub hz).norm
      (fun x => abs_norm_sub_norm_le _ _))) hj

theorem sites_scale (hy : Confined B h Y e) :
    Tendsto (fun j => (Y j).ε^2*((Y j).X.length:ℝ)) atTop (𝓝 1) := by
  have ht := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ((hy.mesh.pow 2).mul_const (editsLimit B))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ (layer_scale hy)
  filter_upwards [hy.control] with j hj
  have hp : 0 < (h j:ℝ) := by
    by_contra! h'
    have he := le_antisymm h' (Nat.cast_nonneg _)
    have heps := (Y j).pos
    rw [hj.1,he,Real.sqrt_zero,div_zero] at heps
    exact lt_irrefl _ heps
  have hh : (Y j).ε^2*(h j:ℝ) = 1 := by
    rw [hj.1,div_pow,one_pow,Real.sq_sqrt hp.le,one_div,inv_mul_cancel₀ hp.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left hj.2.2.2.1 (sq_nonneg (Y j).ε)]

theorem volume_limit (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (H : Mesh.Well R Y) (hp : ∀ᶠ j in atTop, (R j).Pointed (Y j).X) :
    Tendsto (fun j => volumeOf (tags h Y j)) atTop (𝓝 B.b) := by
  have hr := H.ready hy
  have ht := hr.excess_vanish hy hb hm
  have hu := (ht.add (moment_vanish hy (hr.excess_nonneg hy hb hm) ht)).const_mul 100
  rw [add_zero,mul_zero] at hu
  have hi := (sites_scale hy).const_mul B.b
  rw [mul_one] at hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := tendsto_iff_norm_sub_tendsto_zero.mp hi
  have hm' := hu.add hh
  rw [add_zero] at hm'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm'
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [hy.control,H,hp] with j hj hv hpt
  apply (norm_sub_le_norm_sub_add_norm_sub _ (B.b*((Y j).ε^2*((Y j).X.length:ℝ))) _).trans
  refine add_le_add ?_ le_rfl
  have hwide : Wide (Y j).X := fun _ hx _ hy' hn => by
    linarith only [hj.2.1 _ hx _ hy' hn]
  have hs := sum_area_cost hv (Y j).sep.1 hj.2.1 hpt hb hm
  rw [tags,area_label hwide,Real.norm_eq_abs,
    show (∑ t ∈ triples (Y j).X, twiceArea t)/(2*(h j:ℝ)) =
      (Y j).ε^2/2*(∑ t ∈ triples (Y j).X, twiceArea t) by
      rw [hj.1,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      ring,
    show B.b*((Y j).ε^2*((Y j).X.length:ℝ)) =
      (Y j).ε^2/2*(B.b*(2*((Y j).X.length:ℝ))) by ring,
    ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Y j).ε^2/2)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (Y j).ε^2/2)).trans_eq
  ring

/-- The limiting field has exactly the fundamental cell volume, with no
assumption on the number of good triangles or on boundary multiplicities. -/
theorem volume_exact (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (H : Mesh.Well R Y) (hp : ∀ᶠ j in atTop, (R j).Pointed (Y j).X)
    (hc : Converges (tags h Y) z) : volumeOf z = B.b :=
  tendsto_nhds_unique hc.volume (volume_limit hy hb hm H hp)

end Smooth

end PlanarLJ.Cap
