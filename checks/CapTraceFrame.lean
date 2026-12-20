import CapRimTrace
import CapTraceBoundary
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Rim

variable {e n q₀ : Pt}

/-- The principal sixth root is only used as a measurable section.
Continuity at the cut is not needed. -/
def root (q : Pt) : Pt :=
  Push.xy (Complex.exp (((Push.asComplex q).arg / 6 : ℝ) * Complex.I))

theorem root_unit (q : Pt) : unit (root q) := by
  rw [unit,root,Push.norm_xy,Complex.norm_exp_ofReal_mul_I,one_pow]

theorem sixth_root (hq : unit q₀) : sixth (root q₀) = q₀ := by
  suffices he : Push.asComplex (sixth (root q₀)) = Push.asComplex q₀ from
    Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)
  rw [Window.unit_sixth (root_unit q₀)]
  change Complex.exp (((Push.asComplex q₀).arg / 6 : ℝ) * Complex.I)^6 = _
  rw [← Complex.exp_nat_mul,show (↑(6:ℕ):ℂ) *
      (↑((Push.asComplex q₀).arg/6) * Complex.I) =
        ↑(Push.asComplex q₀).arg * Complex.I by push_cast; ring]
  simpa only [Window.asComplex_norm hq,Complex.ofReal_one,one_mul]
    using Complex.norm_mul_exp_arg_mul_I (Push.asComplex q₀)

theorem root_measurable : Measurable root := by
  have hc : Continuous Push.asComplex := by
    have he : Push.asComplex = fun y : Pt => (y.1 : ℂ) + (y.2 : ℂ) * Complex.I :=
      funext fun y => (Complex.re_add_im (Push.asComplex y)).symm
    rw [he]
    fun_prop
  have hm := Complex.measurable_arg.comp hc.measurable
  have ht : Measurable (fun q : Pt =>
      Complex.exp (((Push.asComplex q).arg / 6 : ℝ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (hm.div_const 6)).mul_const _)
  exact (Complex.continuous_re.measurable.comp ht).prodMk
    (Complex.continuous_im.measurable.comp ht)

theorem axes_unit (he : unit e) (hn : unit n) : unit (axes e n) := by
  have hh := axes_d2 he n origin
  simpa only [d2,csub,origin,axes,dot,cross,norm2,mul_zero,zero_mul,add_zero,sub_zero,
    show n.1*n.1+n.2*n.2=1 from hn] using hh

def viewing (x q n : Pt) (hn : unit n) : View where
  p := x
  e := root q
  direction := root_unit q
  ν := axes (root q) n
  normal := axes_unit (root_unit q) hn

theorem viewing_normal (x q : Pt) (hn : unit n) :
    rot (viewing x q n hn).e (viewing x q n hn).ν = n :=
  rot_axes (root_unit q) n

theorem testable {h : ℕ → ℕ} {e : ℝ} {z : Pt → Pt} {J : KernelData B}
    (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hz : Smooth.Converges (Smooth.tags h Y) z) (V : View) (ht : V.Trace z) :
    Testable B Y V := fun _ _ hη h₁ h₂ => V.fits_tags hy hb hm hz ht hη h₁ h₂

end Trace

end PlanarLJ.Cap
