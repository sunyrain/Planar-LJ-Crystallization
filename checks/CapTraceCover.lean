import Mathlib.MeasureTheory.Covering.Vitali
import CapThreshold
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

/-- A boundary square, with a slightly smaller test window inside it.
The enlargement condition is local and is needed only at the selected scale. -/
structure Trial (B : Bulk ℝ) (c : Pt → ℝ) (Y : ℕ → Layer) (μ : Measure Pt)
    (A : Set Pt) (q : ℝ) where
  w : Window
  fits : Fits B Y w
  p : Pt
  r : ℝ
  U : Set Pt
  closed : IsClosed U
  thick : (interior U).Nonempty
  contained : U ⊆ closedBall p r
  separated : ∀ x ∈ A, w.mask.f x = 0
  visible : ∀ x, w.mask.f x ≠ 0 → x ∈ U
  enlargement : μ (closedBall p (3*r)) ≤ (100:ENNReal)*μ U
  pay : (1-q)*μ.real U ≤ w.r*c w.ν - w.slack

def Fine (B : Bulk ℝ) (c : Pt → ℝ) (Y : ℕ → Layer) (μ : Measure Pt)
    (A : Set Pt) (q : ℝ) (x : Pt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : Trial B c Y μ A q, t.r ≤ ε ∧ t.p = x

private theorem trial_cover [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, Fine B c Y μ A q x) :
    ∃ s : Set (Trial B c Y μ A q), s.Countable ∧ s.PairwiseDisjoint Trial.U ∧
      μ (⋃ t ∈ s, t.U) = μ Set.univ := by
  let E := {x | Fine B c Y μ A q x}
  let T := Trial B c Y μ A q
  obtain ⟨s,_,hs,ho,hc⟩ := Vitali.exists_disjoint_covering_ae μ E (Set.univ : Set T) 100
    Trial.r Trial.p Trial.U (fun t _ => t.contained)
    (fun t _ => by simpa using t.enlargement) (fun t _ => t.thick) (fun t _ => t.closed)
    (fun x hx ε he => by
      obtain ⟨t,ht,hp⟩ := hx ε he
      exact ⟨t,Set.mem_univ _,ht,hp⟩)
  refine ⟨s,hs,ho,le_antisymm (measure_mono (Set.subset_univ _)) (measure_mono_ae ?_)⟩
  have he : ∀ᵐ x ∂μ, x ∉ E \ (⋃ t ∈ s, t.U) := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using hc
  filter_upwards [h,he] with x hx hy
  exact fun _ => Classical.byContradiction fun hn => hy ⟨hx,hn⟩

private theorem trial_sum [IsFiniteMeasure μ] {s : Set (Trial B c Y μ A q)}
    (hs : s.Countable) (ho : s.PairwiseDisjoint Trial.U) (hc : μ (⋃ t ∈ s, t.U) = μ Set.univ) :
    HasSum (fun i : s => μ.real i.val.U) (μ.real Set.univ) := by
  letI := hs.to_subtype
  have he : (∑' i : s, μ i.val.U) = μ Set.univ := by
    rw [← hc,Set.biUnion_eq_iUnion,measure_iUnion]
    · exact fun i j hij => ho i.property j.property (fun h => hij (Subtype.ext h))
    exact fun i => i.val.closed.measurableSet
  have hu := ENNReal.summable_toReal (he ▸ measure_ne_top μ Set.univ :
    (∑' i : s, μ i.val.U) ≠ ⊤)
  have hh := hu.hasSum
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),he] at hh
  exact hh

theorem boundary [IsFiniteMeasure μ]
    (h : ∀ A ⊆ D, IsCompact A → ∀ q : ℝ, 0 < q → q < 1 →
       ∀ᵐ x ∂μ, Fine B c Y μ A q x) :
    Boundary B c Y D (μ.real Set.univ) := by
  intro A ha hk δ hd
  let q := δ/(2*(1+δ+μ.real Set.univ))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := by
    rw [show q = δ/(2*(1+δ+μ.real Set.univ)) from rfl,div_lt_one (by positivity)]
    linarith only [hd,show 0 ≤ μ.real Set.univ from measureReal_nonneg]
  obtain ⟨s,hs,ho,hc⟩ := trial_cover (h A ha hk q hq hq')
  have hp : μ.real Set.univ-δ < (1-q)*μ.real Set.univ := by
    have he : q*(2*(1+δ+μ.real Set.univ)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hd,hq,mul_pos hq hd]
  have hh : Tendsto (fun I : Finset s => ∑ t ∈ I, μ.real t.val.U)
      atTop (𝓝 (μ.real Set.univ)) := trial_sum hs ho hc
  obtain ⟨I,hI⟩ := ((hh.const_mul (1-q)).eventually
    (lt_mem_nhds hp)).exists
  let f : Fin I.card → s := fun i => (I.equivFin.symm i).val
  have hi : Function.Injective f := Subtype.val_injective.comp I.equivFin.symm.injective
  refine ⟨I.card,fun i => (f i).val.w,?_,fun i => (f i).val.fits,
    fun i => (f i).val.separated,?_⟩
  · intro x i j hij h₁
    by_contra h₂
    have he := ho (f i).property (f j).property (fun hh => hij (hi (Subtype.ext hh)))
    exact Set.disjoint_left.mp he ((f i).val.visible x h₁) ((f j).val.visible x h₂)
  have hv : (∑ i, μ.real (f i).val.U) = ∑ t ∈ I, μ.real t.val.U := by
    exact (I.equivFin.symm.sum_comp (fun i : I => μ.real i.val.val.U)).trans
      (Finset.sum_finset_coe (fun i : s => μ.real i.val.U) I)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (f i).val.pay)
  rw [← Finset.mul_sum,hv] at ht
  exact sub_le_iff_le_add.mp (hI.le.trans ht)

end Trace

end PlanarLJ.Cap
