import CapCalMask
import CapCalProject
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

def AddTests (T : (Pt → ℝ) → ℝ) :=
  ∀ φ ψ : Pt → ℝ, Test φ → Test ψ → T (fun x => φ x+ψ x) = T φ + T ψ

/-- Domination of an additive functional on nonnegative test functions.
The reference densities can be optimized pointwise. -/
structure Dominates (μ : Measure Pt) (T : (Pt → ℝ) → ℝ) (W : Pt → ℝ) : Prop where
  measurable : Measurable W
  integrable : Integrable W μ
  positive : ∀ x, 0 ≤ W x
  test : ∀ φ : Pt → ℝ, Test φ → (∀ x, 0 ≤ φ x) → T φ ≤ ∫ x, φ x * W x ∂μ

namespace Dominates
variable {μ : Measure Pt} {T : (Pt → ℝ) → ℝ} {U W φ : Pt → ℝ}

private def blend (U W σ : Pt → ℝ) (x : Pt) :=
  σ x * U x + (1-σ x) * W x

private theorem smooth (hT : AddTests T) (hu : Dominates μ T U) (hw : Dominates μ T W)
    (hφ : Test φ) (hp : ∀ x, 0 ≤ φ x) {σ : Pt → ℝ}
    (hs : Test σ) (hr : ∀ x, σ x ∈ Set.Icc (0:ℝ) 1) :
    T φ ≤ ∫ x, φ x * blend U W σ x ∂μ := by
  have h₁ := hφ.times hs
  have h₂ : Test (fun x => φ x * (1-σ x)) :=
    ⟨hφ.smooth.mul (contDiff_const.sub hs.smooth),hφ.cpt.mul_right⟩
  have hs' := hT _ _ h₁ h₂
  rw [show (fun x => φ x*σ x+φ x*(1-σ x)) = φ by ext; ring] at hs'
  rw [hs']
  apply (add_le_add (hu.test _ h₁ fun x => mul_nonneg (hp _) (hr x).1)
    (hw.test _ h₂ fun x => mul_nonneg (hp _) (sub_nonneg.mpr (hr x).2))).trans_eq
  rw [← integral_add (weighted_int hu.integrable h₁) (weighted_int hw.integrable h₂)]
  apply integral_congr_ae
  filter_upwards with x
  unfold blend
  ring

private theorem pass (hu : Dominates μ T U) (hw : Dominates μ T W)
    (hφ : Test φ) (hp : ∀ x, 0 ≤ φ x) {M : ℕ → Pt → ℝ} {σ : Pt → ℝ}
    (hm : ∀ n, Measurable (M n)) (hr : ∀ n x, M n x ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, M n x = σ x)
    (ht : ∀ n, T φ ≤ ∫ x, φ x * blend U W (M n) x ∂μ) :
    T φ ≤ ∫ x, φ x * blend U W σ x ∂μ := by
  have hi : Integrable (fun x => φ x * (U x + W x)) μ :=
    weighted_int (hu.integrable.add hw.integrable) hφ
  apply ge_of_tendsto' (x := atTop) _ ht
  apply tendsto_integral_of_dominated_convergence (fun x => φ x * (U x+W x)) _ hi
  · intro n
    filter_upwards with x
    have hb := hu.positive x
    have hq := hw.positive x
    have hh := (hr n x).1
    have hh' := (hr n x).2
    rw [Real.norm_eq_abs,blend,abs_of_nonneg (mul_nonneg (hp _) (add_nonneg
      (mul_nonneg hh hb) (mul_nonneg (sub_nonneg.mpr hh') hq)))]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hb hh')
      (mul_le_of_le_one_left hq (sub_le_self _ hh))) (hp _)
  · filter_upwards [hl] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp only [blend,hn]
  intro n
  exact (hφ.smooth.continuous.measurable.mul (((hm n).mul hu.measurable).add
    ((measurable_const.sub (hm n)).mul hw.measurable))).aestronglyMeasurable

private theorem cut (hT : AddTests T) (hu : Dominates μ T U) (hw : Dominates μ T W)
    (hφ : Test φ) (hp : ∀ x, 0 ≤ φ x) {K : Set Pt} (hk : IsCompact K) :
    T φ ≤ ∫ x, φ x * blend U W (K.indicator fun _ => (1:ℝ)) x ∂μ :=
  pass hu hw hφ hp (fun n => (mask_test hk n).smooth.continuous.measurable)
    (mask_range K) (Eventually.of_forall (mask_limit hk))
    (fun n => smooth hT hu hw hφ hp (mask_test hk n) (mask_range K n))

theorem minimum [IsFiniteMeasure μ] (hT : AddTests T)
    (hu : Dominates μ T U) (hw : Dominates μ T W) :
    Dominates μ T (fun x => min (U x) (W x)) := by
  refine ⟨hu.measurable.min hw.measurable,hu.integrable.inf hw.integrable,
    fun x => le_min (hu.positive x) (hw.positive x),?_⟩
  intro φ hφ hp
  let E := {x | U x ≤ W x}
  have he : MeasurableSet E := measurableSet_le hu.measurable hw.measurable
  obtain ⟨K,hk,hl⟩ := compact_sequence (μ := μ) he
  have hh : (fun x => min (U x) (W x)) = blend U W (E.indicator fun _ => (1:ℝ)) := by
    ext x
    by_cases hx : U x ≤ W x
    · simp [blend,E,hx]
    simp [blend,E,hx,min_eq_right (le_of_not_ge hx)]
  change T φ ≤ ∫ x, φ x * (fun y => min (U y) (W y)) x ∂μ
  rw [hh]
  apply pass hu hw hφ hp (M := fun n => (K n).indicator (fun _ => 1))
    (fun n => measurable_const.indicator (hk n).measurableSet)
    _ _ (fun n => cut hT hu hw hφ hp (hk n))
  · intro n x
    by_cases hx : x ∈ K n <;> simp [hx]
  filter_upwards [hl] with x hx
  filter_upwards [hx] with n hn
  simp only [Set.indicator,hn]

private def sweep (F : ℕ → Pt → ℝ) : ℕ → Pt → ℝ
  | 0 => F 0
  | n+1 => fun x => min (sweep F n x) (F (n+1) x)

/-- Local choice of controls needs no continuous selection. This holds
on any separable parameter space, including a graph with a branch cut. -/
theorem optimize [IsFiniteMeasure μ] {α : Type} [TopologicalSpace α]
    [TopologicalSpace.SeparableSpace α] [Nonempty α] {V : α → Pt → ℝ}
    (hT : AddTests T) (hv : ∀ a, Dominates μ T (V a))
    (hc : ∀ x, Continuous (fun a => V a x))
    (hw : Integrable W μ) (hr : ∀ᵐ x ∂μ, ∃ a, V a x ≤ W x)
    (hφ : Test φ) (h₀ : ∀ x, 0 ≤ φ x) : T φ ≤ ∫ x, φ x * W x ∂μ := by
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq α
  let F := V ∘ u
  let D := sweep F
  have hd (n : ℕ) : Dominates μ T (D n) := by
    induction n with
    | zero => exact hv _
    | succ n ih => exact minimum hT ih (hv (u (n+1)))
  have ha (x : Pt) : Antitone (fun n => D n x) :=
    antitone_nat_of_succ_le (fun n => min_le_left _ _)
  have hle (x : Pt) (n : ℕ) : D n x ≤ F n x := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  have hb (x : Pt) : BddBelow (Set.range fun n => D n x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hd n).positive _
  let L := fun x => ⨅ n, D n x
  have hp (x : Pt) : 0 ≤ L x := le_ciInf fun n => (hd n).positive x
  have hl (x : Pt) (a : α) : L x ≤ V a x := by
    apply hu.induction_on (p := fun t => L x ≤ V t x) a (isClosed_le continuous_const (hc x))
    exact fun n => (ciInf_le (hb x) n).trans (hle x n)
  have ht : Tendsto (fun n => ∫ x, φ x * D n x ∂μ) atTop (𝓝 (∫ x, φ x * L x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => φ x * D 0 x) _
      (weighted_int (hd 0).integrable hφ)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h₀ x) ((hd n).positive x))]
      exact mul_le_mul_of_nonneg_left (ha x (Nat.zero_le n)) (h₀ _)
    · filter_upwards with x
      exact (tendsto_atTop_ciInf (ha x) (hb x)).const_mul _
    intro n
    exact (weighted_int (hd n).integrable hφ).aestronglyMeasurable
  apply (ge_of_tendsto' ht fun n => (hd n).test φ hφ h₀).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (h₀ x) (hp x))
    (weighted_int hw hφ)
  filter_upwards [hr] with x hx
  obtain ⟨a,hh⟩ := hx
  exact mul_le_mul_of_nonneg_left ((hl x a).trans hh) (h₀ _)

end Dominates

end PlanarLJ.Cap.Calibration
