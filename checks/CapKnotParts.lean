import CapKnotLine
import CapKnotGap
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}

theorem column_test {s : ℝ → ℝ} (hw : Test w) (hs : Integrable s) :
    Integrable (fun p => w p * s p.2) := by
  let U := tsupport w
  have hu : IsCompact U := hw.cpt.isCompact
  have hh := column_on hs hu.measurableSet hu.isBounded
  have he : (fun p => w p * s p.2) = U.indicator (fun p => w p * s p.2) := by
    ext p
    by_cases hp : p ∈ U
    · rw [Set.indicator_of_mem hp]
    rw [Set.indicator_of_notMem hp,image_eq_zero_of_notMem_tsupport hp,zero_mul]
  rw [he,integrable_indicator_iff hu.measurableSet]
  exact hh.bdd_mul hw.smooth.continuous.aestronglyMeasurable
    (hw.cpt.exists_bound_of_continuous hw.smooth.continuous)

namespace Goal
variable (hg : Goal K g l a b) (hf : Source E)
include hg hf

theorem test_fst (hw : Test w) :
    Integrable (fun p => w p * (transport E g l a b p).1) := by
  obtain ⟨C,hC⟩ := hg.bound hf
  simp_rw [mul_comm (w _)]
  exact hw.integrable.bdd_mul (hg.measurable hf).fst.aestronglyMeasurable
    ⟨C,fun p => (norm_fst_le _).trans (hC p)⟩

theorem test_snd (hw : Test w) :
    Integrable (fun p => w p * (transport E g l a b p).2) := by
  obtain ⟨C,hC⟩ := hg.bound hf
  simp_rw [mul_comm (w _)]
  exact hw.integrable.bdd_mul (hg.measurable hf).snd.aestronglyMeasurable
    ⟨C,fun p => (norm_snd_le _).trans (hC p)⟩

variable (he : (∫ t, g t) = τ^2 * volume.real E)
include he

theorem horizontal_parts (hw : Test w) :
    (∫ p, diff e₁ w p * (transport E g l a b p).1) =
      -∫ p, w p * horizontal E (targetWidth E g a b τ) p := by
  have hu := (hg.horizontal_integrable hf τ).bdd_mul hw.smooth.continuous.aestronglyMeasurable
    (hw.cpt.exists_bound_of_continuous hw.smooth.continuous)
  have ht := hg.test_fst hf (hw.partialD e₁)
  erw [integral_prod_symm _ ht,integral_prod_symm _ hu,← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  apply line_parts (c:=l (move (density E τ) g a b y))
    (hf.horizontal_line (targetWidth E g a b τ) y) _ (h_cpt hw.cpt y)
    (h_integrable (hw.partialD e₁) y) (h_deriv hw y)
  intro x
  rw [hf.fst_eq he]
  simp only [cum,horizontal,integral_const_mul,targetWidth]

theorem vertical_parts (hw : Test w) :
    (∫ p, diff e₂ w p * (transport E g l a b p).2) =
      -∫ p, w p * speed (density E τ) g a b p.2 := by
  have hi := hg.vertical_integrable hf he
  have ht := hg.test_snd hf (hw.partialD e₂)
  erw [integral_prod _ ht,integral_prod _ (column_test hw hi),← integral_neg]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  apply line_parts (c:=a) hi _ (v_cpt hw.cpt x)
    (v_integrable (hw.partialD e₂) x) (v_deriv hw x)
  intro y
  rw [hf.snd_eq he,hg.target.move_primitive (hf.scaled τ) (hf.scaled_eq he)]

end Goal

end PlanarLJ.Cap.Knothe
