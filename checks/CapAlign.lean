import CapTagLimit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

open Classical

variable {B : Bulk ℝ} {S : Surface ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer}
  {z : Pt → Pt} {p u : Pt}

private theorem translate_side (N : ℕ) (p t a b x : Pt) :
    leftOf (relocate Real.sqrt N (p+t) a) (relocate Real.sqrt N (p+t) b) (x-t) ↔
    leftOf (relocate Real.sqrt N p a) (relocate Real.sqrt N p b) x := by
  have hr (a) : relocate Real.sqrt N (p+t) a = relocate Real.sqrt N p a - t := by
    change scale _ _ - (p+t) = scale _ _ - p - t
    rw [sub_add_eq_sub_sub]
  have hc (a b : Pt) : csub (a-t) (b-t) = csub a b :=
    sub_sub_sub_cancel_right _ _ _
  rw [leftOf,hr,hr,hc,hc]
  rfl

theorem translate_label (N : ℕ) (p t : Pt) (X : Config ℝ) (x : Pt) :
    label Real.sqrt N (p+t) X (x-t) = label Real.sqrt N p X x := by
  have he : labelWitness Real.sqrt N (p+t) X (x-t) = labelWitness Real.sqrt N p X x := by
    ext v
    simp only [labelWitness,translate_side]
  let take (U : Pt → Prop) := if h : ∃ z, U z then Classical.choose h else origin
  exact congrArg take he

def Single (B : Bulk ℝ) (S : Surface ℝ) (z : Pt → Pt) (p u : Pt) :=
  ∀ᵐ x, asComplex (z x) =
    if crystal B Real.sqrt S.c S.A u (x-p) then (asComplex u)^6 else (0:ℂ)

theorem components (a b : Pt) :
    ‖asComplex a - asComplex b‖ ≤ |a.1-b.1| + |a.2-b.2| :=
  Complex.norm_le_abs_re_add_abs_im _

theorem Converges.integral (hc : Converges (tags h Y) z) :
    Tendsto (fun j => ∫ x, ‖asComplex (tags h Y j x) - asComplex (z x)‖) atTop (𝓝 0) := by
  have ht := hc.first.add hc.second
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
  have h₁ : Integrable (fun x => |(tags h Y j x).1 - (z x).1|) :=
    ((tag_integrable _ _ _ Prod.fst rfl (fun a => Complex.abs_re_le_norm (asComplex a))).sub
      hc.regular.fst).abs
  have h₂ : Integrable (fun x => |(tags h Y j x).2 - (z x).2|) :=
    ((tag_integrable _ _ _ Prod.snd rfl (fun a => Complex.abs_im_le_norm (asComplex a))).sub
      hc.regular.snd).abs
  unfold separation
  simp only [Function.comp_apply]
  rw [← integral_add h₁ h₂]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (h₁.add h₂)
  exact Eventually.of_forall fun _ => components _ _

/-- A single translation of the limiting body suffices to produce the
translations required in the original particle statement. -/
theorem alignment (hc : Converges (tags h Y) z) (hr : Single B S z p u) :
    Tendsto (fun j => L1Error (h j) ((Y j).p+p) (Y j).X
      (crystal B Real.sqrt S.c S.A u) u) atTop (𝓝 0) := by
  refine hc.integral.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [L1Error]
  rw [← integral_sub_right_eq_self (fun x => ‖asComplex
    (label Real.sqrt (h j) ((Y j).p+p) (Y j).X x) -
    (if crystal B Real.sqrt S.c S.A u x then (asComplex u)^6 else (0:ℂ))‖) p]
  apply integral_congr_ae
  filter_upwards [hr] with x hx
  rw [translate_label,hx]
  rfl

end Smooth

end PlanarLJ.Cap
