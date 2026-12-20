import CapPushPair
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

open Metric
open Classical
variable {μ : Measure Pt} {v p : Pt} {f g A B U W : Pt → ℝ}

theorem Carries.mul_const (h : Carries μ v f A) (a : ℝ) :
    Carries μ v (fun x => f x*a) (fun x => A x*a) := by
  intro φ hφ
  simp_rw [mul_right_comm (f _) a,← mul_assoc (φ _),integral_mul_const,h φ hφ]

theorem Slope.residual (F : Slope μ f A B) (H : Slope μ g U W) (a : ℝ) :
    Slope μ (fun x => f x-g x*a) (fun x => A x-U x*a) (fun x => B x-W x*a) := by
  refine ⟨F.field.sub (H.field.mul_const a),F.fst.sub (H.fst.mul_const a),
    F.snd.sub (H.snd.mul_const a),?_,?_⟩
  · simpa only [Pi.neg_apply,sub_eq_add_neg] using F.along₁.add
      (H.along₁.mul_const a).neg F.field (H.field.mul_const a).neg F.fst (H.fst.mul_const a).neg
  simpa only [Pi.neg_apply,sub_eq_add_neg] using F.along₂.add
    (H.along₂.mul_const a).neg F.field (H.field.mul_const a).neg F.snd (H.snd.mul_const a).neg

variable [IsFiniteMeasure μ]

theorem Flat.sub_mul (hf : Flat μ f p) (hg : Flat μ g p)
    (hi : Integrable f μ) (hj : Integrable g μ) (a : ℝ) :
    Flat μ (fun y => f y-g y*a) p := by
  intro δ hd
  let t := δ / (1+|a|)
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [hf _ ht,hg _ ht] with r hr hs
  have ha : Integrable (fun y => |f y-f p|) μ := (hi.sub (integrable_const _)).abs
  have hb : Integrable (fun y => |g y-g p|) μ := (hj.sub (integrable_const _)).abs
  have he : t*r + t*r*|a| = δ*r := by unfold t; field_simp
  apply le_trans _ ((add_le_add hr (mul_le_mul_of_nonneg_right hs (abs_nonneg a))).trans_eq he)
  rw [← integral_mul_const,← integral_add ha.integrableOn (hb.mul_const _).integrableOn]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (ha.add (hb.mul_const _)).integrableOn
  filter_upwards with y
  change |f y-g y*a-(f p-g p*a)| ≤ |f y-f p| + |g y-g p| * |a|
  rw [show f y-g y*a-(f p-g p*a) = (f y-f p)-(g y-g p)*a by ring,← abs_mul]
  exact abs_sub _ _

/-- Transfer a common pure phase to one component: after subtracting
the frozen phase times the occupation the derivative vanishes at p. -/
theorem Slope.component (F : Slope μ f A B) (H : Slope μ g U W)
    (hu : ∀ᵐ x, g x = 0 ∧ f x = 0 ∨ g x = 1)
    (hv : ∀ᶠ r in 𝓝[>] (0:ℝ), r^2 ≤ ∫ y in closedBall p r, 1-g y)
    (ha : Flat μ A p) (hb : Flat μ B p) (hx : Flat μ U p) (hy : Flat μ W p)
    {a : ℝ} (h₁ : A p = U p*a) (h₂ : B p = W p*a) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ y in closedBall p r, |f y-g y*a|) ≤ δ*r^2 := by
  apply (F.residual H a).vacuum H.field _ hv (ha.sub_mul hx F.fst H.fst a)
    (hb.sub_mul hy F.snd H.snd a) (sub_eq_zero.mpr h₁) (sub_eq_zero.mpr h₂)
  filter_upwards [hu] with x h
  rcases h with ⟨h,h'⟩|h
  · simp [h,h']
  exact Or.inr h
end Chain
end PlanarLJ.Cap.Push
