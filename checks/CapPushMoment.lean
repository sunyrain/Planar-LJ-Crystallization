import CapPushUnique
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

/-- One filter is used for all functions, all products and both
derivative directions. We never require pointwise convergence on
the support of the singular derivative. -/
def tailFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tail_le : (tailFilter : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

private theorem tail_bounded {f : ℕ → ℝ} {K : ℝ} (h : ∀ n, |f n| ≤ K) :
    ∃ t, Tendsto f tailFilter (𝓝 t) := by
  have hs : Set.Icc (-K) K ∈ Ultrafilter.map f tailFilter :=
    Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp (Eventually.of_forall fun n =>
      abs_le.mp (h n)))
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hs
  rw [Ultrafilter.coe_map] at ht
  exact ⟨t,ht⟩

private theorem weak_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : ℕ → E} {C : ℝ} (h : ∀ n, ‖u n‖ ≤ C) :
    ∃ y : E, ∀ x : E, Tendsto (fun n => Inner.inner ℝ (u n) x) tailFilter
      (𝓝 (Inner.inner ℝ y x)) := by
  have hb (x : E) (n : ℕ) : |Inner.inner ℝ (u n) x| ≤ C*‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  choose v hv using fun x => tail_bounded (hb x)
  let L : E →ₗ[ℝ] ℝ := {
    toFun := v
    map_add' := fun x y => tendsto_nhds_unique (hv (x+y))
      (by simpa only [inner_add_right] using (hv x).add (hv y))
    map_smul' := fun r x => tendsto_nhds_unique (hv (r • x))
      (by simpa only [real_inner_smul_right,RingHom.id_apply,smul_eq_mul]
        using (hv x).const_mul r) }
  let A := L.mkContinuous C fun x => by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (hv x).abs (hb x)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm A,fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hv x

structure Bounded (f : Pt → ℝ) : Prop where
  integrable : Integrable f
  unit : ∀ᵐ x, |f x| ≤ 1

structure Mean (μ : Measure Pt) (f m : Pt → ℝ) : Prop where
  square : MemLp m 2 μ
  weak : ∀ g : Pt → ℝ, MemLp g 2 μ →
    Tendsto (fun n => ∫ x, g x * avg n f x ∂μ) tailFilter (𝓝 (∫ x, g x * m x ∂μ))

variable {μ : Measure Pt} {f g : Pt → ℝ}

theorem Bounded.mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun x => f x * g x) := by
  refine ⟨hg.integrable.bdd_mul' hf.integrable.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hf.unit : ∀ᵐ x, ‖f x‖ ≤ 1),?_⟩
  filter_upwards [hf.unit,hg.unit] with x hx hy
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private theorem inner_int {a b : Lp ℝ 2 μ} (ha : ⇑a =ᵐ[μ] f) (hb : ⇑b =ᵐ[μ] g) :
    Inner.inner ℝ a b = ∫ x, g x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x hx hy
  rw [hx,hy]
  rfl

theorem Bounded.mean (hf : Bounded f) (μ : Measure Pt) [IsFiniteMeasure μ] :
    ∃ m, Mean μ f m := by
  have hl (n : ℕ) : MemLp (avg n f) 2 μ :=
    MemLp.of_bound (avg_smooth hf.integrable n).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact avg_bound hf.unit n x)
  let u := fun n => (hl n).toLp (avg n f)
  have hh : MemLp (fun _ : Pt => (1:ℝ)) 2 μ := memLp_const _
  have hu (n : ℕ) : ‖u n‖ ≤ ‖hh.toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hl n).coeFn_toLp,hh.coeFn_toLp] with x hx hy
    change u n x = avg n f x at hx
    rw [hx,hy,norm_one,Real.norm_eq_abs]
    exact avg_bound hf.unit n x
  obtain ⟨y,hy⟩ := weak_limit hu
  refine ⟨y,Lp.memLp y,fun g hg => ?_⟩
  have ht := hy (hg.toLp g)
  rw [inner_int (a := y) EventuallyEq.rfl hg.coeFn_toLp] at ht
  exact ht.congr fun n => inner_int (hl n).coeFn_toLp hg.coeFn_toLp

end Chain
end PlanarLJ.Cap.Push
