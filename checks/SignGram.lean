import SignActual
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Gram

variable {B : Bulk ℝ}

/-- The factor multiplying the density in the Fourier quadratic form. -/
def power (X : Config ℝ) (a : Pt → ℝ) (ξ : Pt) :=
  (vsum X (fun x => a x * Real.cos (angle ξ x)))^2 +
    (vsum X (fun x => a x * Real.sin (angle ξ x)))^2

theorem power_cont (X : Config ℝ) (a : Pt → ℝ) : Continuous (power X a) := by
  have hs (f : Pt → Pt → ℝ) (h : ∀ x, Continuous (f x)) :
      Continuous (fun ξ => vsum X (fun x => f x ξ)) := by
    induction X with
    | nil => exact continuous_const
    | cons x _ ih => exact (h x).add ih
  exact ((hs (fun x ξ => a x * Real.cos (angle ξ x))
    (by intro x; unfold angle dot; fun_prop)).pow 2).add
      ((hs (fun x ξ => a x * Real.sin (angle ξ x))
        (by intro x; unfold angle dot; fun_prop)).pow 2)

theorem finite_integral {f : Pt → Pt → ℝ} (hf : ∀ x, Integrable (f x) volume)
    (X : Config ℝ) :
    Integrable (fun ξ => vsum X (fun x => f x ξ)) volume ∧
    (∫ ξ, vsum X (fun x => f x ξ)) = vsum X (fun x => ∫ ξ, f x ξ) := by
  induction X with
  | nil => simp [vsum]
  | cons x X ih =>
    refine ⟨(hf x).add ih.1,?_⟩
    change (∫ ξ, f x ξ + vsum X (fun y => f y ξ)) = _
    rw [integral_add (hf x) ih.1,ih.2]
    rfl

/-- Scaling the Fourier variable in the power factor leaves the density
fixed and dilates the sites in the kernel. -/
theorem dilation (J : KernelData B) (X : Config ℝ) (a : Pt → ℝ) (c : ℝ) :
    Integrable (fun ξ => J.density ξ * power X a (scale c ξ)) volume ∧
      (∫ ξ, J.density ξ * power X a (scale c ξ)) =
        quadratic X (fun x y => J.H (c^2 * d2 x y)) a := by
  let f := fun x y ξ => a x * a y * RealCheck.wave J.density (scale c x) (scale c y) ξ
  have hw (x y : Pt) : Integrable (RealCheck.wave J.density x y) volume := by
    have h : Integrable J.density volume := J.integrable
    have ht : Continuous (fun ξ => Real.cos (angle ξ x - angle ξ y)) := by
      unfold angle dot
      fun_prop
    apply h.norm.mono' (h.1.mul ht.aestronglyMeasurable)
    filter_upwards with ξ
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h₁ (x : Pt) := finite_integral (f := f x)
    (fun y => (hw _ _).const_mul (a x * a y)) X
  have h₂ := finite_integral (fun x => (h₁ x).1) X
  have he : (fun ξ => J.density ξ * power X a (scale c ξ)) =
      fun ξ => vsum X (fun x => vsum X (fun y => f x y ξ)) := by
    funext ξ
    have h (x : Pt) : angle ξ (scale c x) = angle (scale c ξ) x := by
      unfold angle dot scale
      ring
    simpa only [power,total2,f,RealCheck.wave,h] using
      (wave_squares X a (fun _ => J.density ξ) (scale c ξ)).symm
  rw [he]
  refine ⟨h₂.1,h₂.2.trans ?_⟩
  have hi (x y : Pt) : (∫ ξ, f x y ξ) = J.H (c^2 * d2 x y) * a x * a y := by
    have hd : d2 (scale c x) (scale c y) = c^2 * d2 x y := by
      unfold d2 norm2 dot csub scale
      ring
    rw [← hd,← J.transform]
    simp only [f,integral_const_mul,cosineKernel]
    rw [show J.density = (fun ξ => J.W (norm2 ξ)) from rfl]
    ring
  simp_rw [(h₁ _).2,hi]
  rfl

theorem finite_limit (X : Config ℝ) {f : Pt → ℝ → ℝ} {g : Pt → ℝ}
    (hf : ∀ x, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun c => vsum X (fun x => f x c)) atTop (𝓝 (vsum X g)) := by
  induction X with
  | nil => exact tendsto_const_nhds
  | cons x _ ih => exact (hf x).add ih

theorem finite_lower (X : Config ℝ) {g : Pt → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ vsum X g ∧ ∀ x ∈ X, g x ≤ vsum X g := by
  induction X with
  | nil => simp [vsum]
  | cons x X ih =>
    change 0 ≤ g x + vsum X g ∧ ∀ y ∈ x :: X, g y ≤ g x + vsum X g
    refine ⟨add_nonneg (hg _) ih.1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact le_add_of_nonneg_right ih.1
    exact (ih.2 _ h).trans (le_add_of_nonneg_left (hg _))

theorem decay (J : KernelData B) : Tendsto J.H atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t => J.decay / t^3)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.norm_eq_abs,le_div_iff₀ (pow_pos ht _)]
    exact J.tail t ht
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))

/-- At large dilations the surviving terms are all on equal pairs of
sites. Equal entries in the list carry the same coefficient. -/
theorem active (hb : B.correct) (J : KernelData B) (h₀ : 0 < J.H 0) (X : Config ℝ) (a : Pt → ℝ)
    (ha : ∃ x ∈ X, a x ≠ 0) : ∃ ξ, 0 < power X a ξ := by
  classical
  let k := fun x y : Pt => if x = y then J.H 0 else 0
  have hk (x y : Pt) : Tendsto (fun c : ℝ => J.H (c^2 * d2 x y)) atTop (𝓝 (k x y)) := by
    by_cases h : x = y
    · subst y
      simp [k,d2,norm2,dot,csub]
    have hd : 0 < d2 x y := by
      by_contra! hn
      unfold d2 norm2 dot csub at hn
      apply h
      exact Prod.ext (by nlinarith [sq_nonneg (x.2-y.2)])
        (by nlinarith [sq_nonneg (x.1-y.1)])
    rw [show k x y = 0 from if_neg h]
    exact (decay J).comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const hd)
  have hl : Tendsto (fun c : ℝ => quadratic X (fun x y => J.H (c^2 * d2 x y)) a)
      atTop (𝓝 (quadratic X k a)) :=
    finite_limit X (fun x => finite_limit X
      (fun y => ((hk x y).mul_const (a x)).mul_const (a y)))
  have hr (x : Pt) : ∀ y, 0 ≤ k x y * a x * a y := by
    intro y
    unfold k
    split
    · subst y
      rw [mul_assoc]
      exact mul_nonneg h₀.le (mul_self_nonneg _)
    simp
  obtain ⟨x,hx,hax⟩ := ha
  have hv : 0 < k x x * a x * a x := by
    rw [show k x x = J.H 0 from if_pos rfl,mul_assoc]
    exact mul_pos h₀ (mul_self_pos.mpr hax)
  have hp : 0 < quadratic X k a :=
    (hv.trans_le ((finite_lower X (hr x)).2 _ hx)).trans_le
      ((finite_lower X (fun z => (finite_lower X (hr z)).1)).2 _ hx)
  by_contra! hn
  apply hp.not_ge
  apply le_of_tendsto hl
  filter_upwards with c
  rw [← (dilation J X a c).2]
  exact integral_nonpos fun ξ => mul_nonpos_of_nonneg_of_nonpos
    (J.density_nonneg hb ξ) (hn _)

end Gram

/-- Strict positive definiteness of the comparison kernel for any
configuration and nonzero real site weight. -/
theorem gram_strict {B : Bulk ℝ} (hb : B.correct) (J : KernelData B)
    (hcont : Continuous J.density) (hd : Dense {ξ | 0 < J.density ξ})
    (X : Config ℝ) (a : Pt → ℝ) (ha : ∃ x ∈ X, a x ≠ 0) :
    0 < quadratic X J.kernel a := by
  have hw : 0 ≤ J.density := J.density_nonneg hb
  obtain ⟨ξ,hξ⟩ := hd.nonempty
  have h₀ : 0 < J.H 0 := by
    have hpos := integral_pos_of_integrable_nonneg_nonzero hcont J.integrable hw
      (show 0 < J.density ξ from hξ).ne'
    have he := J.transform 0 0
    simp only [cosineKernel,RealCheck.wave,sub_self,Real.cos_zero,mul_one,d2,csub,
      norm2,dot,zero_mul,add_zero] at he
    exact hpos.trans_eq he
  obtain ⟨η,hη⟩ := Gram.active hb J h₀ X a ha
  obtain ⟨t,ht,ht'⟩ := hd.exists_mem_open
    (isOpen_lt continuous_const (Gram.power_cont X a)) ⟨η,hη⟩
  have he := Gram.dilation J X a 1
  simp only [scale,one_mul,one_pow,Prod.mk.eta] at he
  apply lt_of_lt_of_eq _ he.2
  apply integral_pos_of_integrable_nonneg_nonzero (hcont.mul (Gram.power_cont X a)) he.1
  · intro u
    exact mul_nonneg (hw u) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (mul_pos (show 0 < J.density t from ht) (show 0 < Gram.power X a t from ht')).ne'

end Interpolation

end PlanarLJ.Spectral
