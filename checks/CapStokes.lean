import CapStokesWeak
import CapPushField
import CapTagLimit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Push

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer}
  {R : ℕ → Mesh} {e : ℝ}

private theorem raise_price {z : Pt → ℝ} {C D η : ℝ} (hw : Weak z C η) (h : C ≤ D) :
    Weak z D η := by
  refine ⟨hw.price.trans h,hw.error,?_⟩
  intro f g hf hg A hu
  have hp : 0 ≤ A := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hu 0)
  exact (hw.test f g hf hg A hu).trans (add_le_add (mul_le_mul_of_nonneg_right h hp) le_rfl)

/-- On confined layers the defect tends to zero and one common
variation bound suffices for the entire tail of the sequence. -/
theorem Mesh.Family.fitted (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) : Fitted (tags h Y) (2400*(e+1)) := by
  have ht := ((H.well.ready hy).excess_vanish hy hb hm).sqrt.const_mul 180
  rw [Real.sqrt_zero,mul_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [H.well,H.pointed,hy.control,hy.energy 1 zero_lt_one] with j hj hp hc he
  have hscale : Stokes.scaleN (h j) = (Y j).ε := hc.1.symm
  have hh := Stokes.weak hj hp (Y j).sep.1 hc.2.1 hb hm (h j) (Y j).p
  rw [hscale] at hh
  have hprice := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2400 by norm_num)
  exact ⟨raise_price hh.1 hprice,raise_price hh.2 hprice⟩

/-- Strong compactness of the actual sixth-power labels, without any
a priori compactness or variation assumption on those labels. -/
theorem Mesh.Family.compact_tags (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) :
    ∃ u z, StrictMono u ∧ Converges (tags h Y ∘ u) z ∧ Profile (box B) (2400*(e+1)) z :=
  Smooth.compact_tags hy (H.fitted hy hb hm)

end Push

end PlanarLJ.Cap
