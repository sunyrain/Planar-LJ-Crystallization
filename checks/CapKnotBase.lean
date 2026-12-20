import CapSliceBase
import CapQuantSpeed
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

structure Source (E : Set Pt) : Prop where
  meas : MeasurableSet E
  bounded : Bornology.IsBounded E
  pos : 0 < volume.real E

structure Goal (K : Set Pt) (g l : ℝ → ℝ) (a b : ℝ) : Prop where
  target : Target g a b
  meas : Measurable g
  left : Measurable l
  bounded : Bornology.IsBounded K
  along : ∀ y ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0:ℝ) 1, (l y + g y*t,y) ∈ K

def row (E : Set Pt) (y : ℝ) : ℝ → ℝ := (fiber E y).indicator (fun _ => 1)

/-- Both ranks are independent of the target and the scale. We use zero
on a fibre of zero length. -/
def rank (E : Set Pt) (p : Pt) : Pt :=
  (fraction (row E p.2) p.1,fraction (width E) p.2)

def draw (g l : ℝ → ℝ) (a b : ℝ) (r : Pt) : Pt :=
  let y := inverse g a b (r.2*(∫ x, g x))
  (l y + g y*r.1,y)

def transport (E : Set Pt) (g l : ℝ → ℝ) (a b : ℝ) (p : Pt) : Pt :=
  draw g l a b (rank E p)

def density (E : Set Pt) (τ y : ℝ) := τ^2 * width E y

def gap (E : Set Pt) (g : ℝ → ℝ) (a b τ : ℝ) (p : Pt) :=
  let s := speed (density E τ) g a b p.2
  s + τ^2/s - 2*τ

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ}

namespace Source
variable (hf : Source E)
include hf

theorem fiber_meas (y : ℝ) : MeasurableSet (fiber E y) := measurable_prodMk_right hf.meas

theorem fiber_bounded (y : ℝ) : Bornology.IsBounded (fiber E y) := by
  obtain ⟨C,hC⟩ := hf.bounded.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨C,fun x hx =>
    (norm_fst_le (x,y)).trans (hC (x,y) hx)⟩

theorem row_density (y : ℝ) : Density (row E y) := by
  refine ⟨(integrable_indicator_iff (hf.fiber_meas y)).mpr
    (integrableOn_const (hf.fiber_bounded y).measure_lt_top.ne),?_⟩
  exact Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem row_integral (y : ℝ) : (∫ x, row E y x) = width E y := by
  rw [row,integral_indicator (hf.fiber_meas y),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem width_integral : (∫ y, width E y) = volume.real E := by
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrable_indicator_iff hf.meas).mpr (integrableOn_const hf.bounded.measure_lt_top.ne)
  rw [show width E = fun y => ∫ x, E.indicator (fun _ => (1:ℝ)) (x,y) from
    funext fun y => (hf.row_integral y).symm,← integral_prod_symm _ hi,
    integral_indicator hf.meas,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem width_density : Density (width E) := by
  refine ⟨?_,Eventually.of_forall (width_nonneg E)⟩
  by_contra h
  exact hf.pos.ne' (hf.width_integral.symm.trans (integral_undef h))

theorem scaled (τ : ℝ) : Density (density E τ) :=
  ⟨hf.width_density.integrable.const_mul _,Eventually.of_forall
    fun _ => mul_nonneg (sq_nonneg τ) (width_nonneg _ _)⟩

theorem scaled_integral (τ : ℝ) : (∫ t, density E τ t) = τ^2 * volume.real E := by
  simp only [density,integral_const_mul,hf.width_integral]

theorem rank_mem (p : Pt) :
    (rank E p).1 ∈ Set.Icc (0:ℝ) 1 ∧ (rank E p).2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(hf.row_density _).fraction_range _,hf.width_density.fraction_range _⟩

theorem rank_measurable : Measurable (rank E) := by
  let U := {z : ℝ × Pt | (z.1,z.2.2) ∈ E ∧ z.1 ≤ z.2.1}
  have hu : MeasurableSet U :=
    ((measurable_fst.prodMk measurable_snd.snd) hf.meas).inter
      (measurableSet_le measurable_fst measurable_snd.fst)
  have h (p : Pt) : cum (row E p.2) p.1 = volume.real ((fun x => (x,p)) ⁻¹' U) := by
    rw [cum,row,integral_indicator (hf.fiber_meas p.2),
      Measure.restrict_restrict (hf.fiber_meas p.2),setIntegral_const,smul_eq_mul,mul_one]
    rfl
  refine Measurable.prodMk ?_ (hf.width_density.fraction_continuous.measurable.comp measurable_snd)
  simp only [fraction,h,hf.row_integral]
  exact (measurable_measure_prodMk_right (μ:=volume) hu).ennreal_toReal.div
    ((width_measurable hf.meas).comp measurable_snd)

end Source

namespace Goal
variable (hg : Goal K g l a b)
include hg

theorem draw_measurable : Measurable (draw g l a b) := by
  have hm := hg.target.inverse_continuous.measurable.comp
    (measurable_snd.mul_const (∫ x, g x) : Measurable (fun r : Pt => r.2 * (∫ x, g x)))
  exact ((hg.left.comp hm).add ((hg.meas.comp hm).mul measurable_fst)).prodMk hm

theorem draw_mem {r : Pt} (hr : r.1 ∈ Set.Icc (0:ℝ) 1) : draw g l a b r ∈ K :=
  hg.along _ (hg.target.chosen _).1 _ hr

theorem measurable (hf : Source E) : Measurable (transport E g l a b) :=
  hg.draw_measurable.comp hf.rank_measurable

theorem mem (hf : Source E) (p : Pt) : transport E g l a b p ∈ K :=
  hg.draw_mem (hf.rank_mem p).1

theorem bound (hf : Source E) : ∃ C, ∀ p, ‖transport E g l a b p‖ ≤ C := by
  obtain ⟨C,hC⟩ := hg.bounded.exists_norm_le
  exact ⟨C,fun p => hC _ (hg.mem hf p)⟩

end Goal

namespace Source
variable (hf : Source E) (he : (∫ t, g t) = τ^2 * volume.real E)
include hf he

theorem scaled_eq : (∫ y, density E τ y) = ∫ t, g t :=
  (hf.scaled_integral τ).trans he.symm

theorem snd_eq (l : ℝ → ℝ) (a b : ℝ) (p : Pt) :
    (transport E g l a b p).2 = move (density E τ) g a b p.2 := by
  change inverse g a b (fraction (width E) p.2 * (∫ x, g x)) =
    inverse g a b (cum (density E τ) p.2)
  congr 1
  simp only [fraction,cum,density,integral_const_mul,he,hf.width_integral]
  field_simp [hf.pos.ne']

theorem fst_eq (l : ℝ → ℝ) (a b : ℝ) (p : Pt) :
    (transport E g l a b p).1 =
      l (move (density E τ) g a b p.2) +
        g (move (density E τ) g a b p.2) / width E p.2 * cum (row E p.2) p.1 := by
  rw [← hf.snd_eq he l a b p]
  change l (transport E g l a b p).2 +
    g (transport E g l a b p).2 * fraction (row E p.2) p.1 = _
  rw [fraction,hf.row_integral]
  ring

end Source

end PlanarLJ.Cap.Knothe
