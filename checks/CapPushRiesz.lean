import CapPushSite
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ENNReal
open CompactlySupported RealRMK

namespace Riesz
theorem finite_riesz (Λ : C_c(Pt,ℝ) →ₚ[ℝ] ℝ) {K : ℝ}
    (h : ∀ f : C_c(Pt,ℝ), (∀ x, |f x| ≤ 1) → Λ f ≤ K) :
    IsFiniteMeasure (rieszMeasure Λ) := by
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := K))⟩
  have hm : Monotone fun n : ℕ => Metric.closedBall (0:Pt) (n:ℝ) :=
    fun _ _ hn => Metric.closedBall_subset_closedBall (by exact_mod_cast hn)
  rw [← Metric.iUnion_closedBall_nat (0:Pt),hm.measure_iUnion]
  apply iSup_le
  intro n
  have hc := isCompact_closedBall (0:Pt) (n:ℝ)
  obtain ⟨f,hf,_,hk,hr⟩ := exists_continuous_one_zero_of_isCompact hc
    isClosed_empty (Set.disjoint_empty _)
  let g : C_c(Pt,ℝ) := ⟨f,hk⟩
  exact (rieszMeasure_le_of_eq_one Λ (f := g) (fun x => (hr x).1) hc
    (fun _ hx => hf hx)).trans (ENNReal.ofReal_le_ofReal (h g fun x =>
      (abs_of_nonneg (hr x).1).trans_le (hr x).2))


abbrev Pair := C_c(Pt,ℝ) × C_c(Pt,ℝ)

/-- The least common upper bound of both components. On the odd
diagonal (f,-f) this equals the uniform norm. -/
private def ceiling (g : Pair) : ℝ := ⨆ x : Pt, max (g.1 x) (g.2 x)

private theorem under (g : Pair) (x : Pt) :
    g.1 x ≤ ceiling g ∧ g.2 x ≤ ceiling g := by
  obtain ⟨A,ha⟩ := g.1.hasCompactSupport.exists_bound_of_continuous (map_continuous g.1)
  obtain ⟨B,hb⟩ := g.2.hasCompactSupport.exists_bound_of_continuous (map_continuous g.2)
  apply max_le_iff.mp
  refine le_ciSup (f := fun x => max (g.1 x) (g.2 x)) ?_ x
  refine ⟨max A B,?_⟩
  rintro _ ⟨y,rfl⟩
  exact max_le_max ((le_abs_self _).trans (ha y)) ((le_abs_self _).trans (hb y))

private theorem ceiling_le (g : Pair) (K : ℝ) (h : ∀ x, g.1 x ≤ K ∧ g.2 x ≤ K) :
    ceiling g ≤ K :=
  ciSup_le (fun x => max_le (h x).1 (h x).2)

private theorem ceiling_smul (r : ℝ) (hr : 0 < r) (g : Pair) :
    ceiling (r • g) = r * ceiling g := by
  apply le_antisymm
  · exact ceiling_le _ _ fun x => ⟨mul_le_mul_of_nonneg_left (under g x).1 hr.le,
      mul_le_mul_of_nonneg_left (under g x).2 hr.le⟩
  rw [mul_comm,← le_div_iff₀ hr]
  apply ceiling_le
  intro x
  rw [le_div_iff₀ hr,le_div_iff₀ hr,mul_comm,mul_comm (g.2 x)]
  exact under (r • g) x

private theorem ceiling_add (g h : Pair) : ceiling (g+h) ≤ ceiling g + ceiling h :=
  ceiling_le _ _ fun x => ⟨add_le_add (under g x).1 (under h x).1,
    add_le_add (under g x).2 (under h x).2⟩

private def graph (p : Submodule ℝ C_c(Pt,ℝ)) : Submodule ℝ Pair where
  carrier := {g | g.1 ∈ p ∧ g.2 = -g.1}
  add_mem' := by
    rintro f g ⟨hf,he⟩ ⟨hg,hg'⟩
    exact ⟨p.add_mem hf hg,by simp [he,hg',add_comm]⟩
  zero_mem' := ⟨p.zero_mem,by simp⟩
  smul_mem' := by
    rintro r f ⟨hf,he⟩
    exact ⟨p.smul_mem r hf,by simp [he]⟩

private def first (p : Submodule ℝ C_c(Pt,ℝ)) : graph p →ₗ[ℝ] p where
  toFun g := ⟨g.val.1,g.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {p : Submodule ℝ C_c(Pt,ℝ)} {K : ℝ}

private theorem extend (L : p →ₗ[ℝ] ℝ) (hk : 0 ≤ K)
    (h : ∀ (f : p) (R : ℝ), (∀ x, |f.val x| ≤ R) → L f ≤ K*R) :
    ∃ G : Pair →ₗ[ℝ] ℝ, (∀ f : p, G (f.val,-f.val) = L f) ∧
      (∀ g, G g ≤ K*ceiling g) ∧ ∀ g : Pair, 0 ≤ g → 0 ≤ G g := by
  obtain ⟨G,hg,hb⟩ := exists_extension_of_le_sublinear ⟨graph p,L.comp (first p)⟩
    (fun g => K * ceiling g)
    (fun r hr g => by dsimp only; rw [ceiling_smul _ hr]; ring)
    (fun g h => (mul_le_mul_of_nonneg_left (ceiling_add g h) hk).trans_eq (mul_add _ _ _))
    (fun g => h (first p g) _ (by
      intro x
      have h₂ : g.val.2 = -g.val.1 := g.property.2
      have h₃ := under g.val x
      rw [h₂,CompactlySupportedContinuousMap.neg_apply] at h₃
      exact abs_le.mpr ⟨neg_le.mp h₃.2,h₃.1⟩))
  refine ⟨G,fun f => hg ⟨(f.val,-f.val),f.property,rfl⟩,hb,?_⟩
  intro g h₀
  have hn : ceiling (-g) ≤ 0 := ceiling_le _ _ fun x =>
    ⟨neg_nonpos.mpr (h₀.1 x),neg_nonpos.mpr (h₀.2 x)⟩
  have ht := (hb (-g)).trans (mul_nonpos_of_nonneg_of_nonpos hk hn)
  rwa [map_neg,neg_nonpos] at ht

/-- Signed representation on any real test subspace. Extending
(f,-f) against the common one-sided maximum makes the extension
positive on both coordinate axes. -/
theorem signed (L : p →ₗ[ℝ] ℝ) (hk : 0 ≤ K)
    (h : ∀ (f : p) (R : ℝ), (∀ x, |f.val x| ≤ R) → L f ≤ K*R) :
    ∃ μ ν : Measure Pt, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : p, L f = (∫ x, f.val x ∂μ) - ∫ x, f.val x ∂ν := by
  obtain ⟨G,hg,hb,hp⟩ := extend L hk h
  let P : C_c(Pt,ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (G.comp (LinearMap.inl ℝ _ _))
      (fun f hf => hp (f,0) ⟨hf,le_rfl⟩)
  let Q : C_c(Pt,ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (G.comp (LinearMap.inr ℝ _ _))
      (fun f hf => hp (0,f) ⟨le_rfl,hf⟩)
  refine ⟨rieszMeasure P,rieszMeasure Q,finite_riesz P (K := K) ?_,
    finite_riesz Q (K := K) ?_,?_⟩
  · intro f hf
    have ht : ceiling (f,0) ≤ 1 :=
      ceiling_le _ _ fun x => ⟨(le_abs_self _).trans (hf x),zero_le_one⟩
    exact (hb (f,0)).trans (mul_le_of_le_one_right hk ht)
  · intro f hf
    have ht : ceiling (0,f) ≤ 1 :=
      ceiling_le _ _ fun x => ⟨zero_le_one,(le_abs_self _).trans (hf x)⟩
    exact (hb (0,f)).trans (mul_le_of_le_one_right hk ht)
  intro f
  rw [integral_rieszMeasure,integral_rieszMeasure,← hg]
  change G _ = G (f.val,0) - G (0,f.val)
  rw [← map_sub]
  simp

end Riesz
end PlanarLJ.Cap.Push
