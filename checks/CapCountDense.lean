import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import CapCountBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

variable {Y : ℕ → Layer} {K : Set Pt} {C : ℝ}

theorem mono (Z : Layer) {f g : Pt → ℝ}
    (h : ∀ x ∈ Z.X, f (Z.point x) ≤ g (Z.point x)) : count Z f ≤ count Z g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx =>
    h x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)) Z.pos.le

theorem absolute (Z : Layer) {f : Pt → ℝ} {R : ℝ} (hc : count Z (fun _ => 1) ≤ C)
    (hr : 0 ≤ R) (hf : ∀ x ∈ Z.X, |f (Z.point x)| ≤ R) :
    |count Z f| ≤ C*R := by
  have he := mono Z (f := fun p => |f p|) (g := fun _ => R) hf
  unfold count at *
  rw [abs_mul,abs_of_pos Z.pos]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) Z.pos.le).trans
  refine he.trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc ⊢
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hr

def ext (K : Set Pt) (g : C(K,ℝ)) (x : Pt) := if h : x ∈ K then g ⟨x,h⟩ else 0

theorem dense_limit (hk : IsCompact K) (hc : 0 < C)
    (h : ∀ j, count (Y j) (fun _ => 1) ≤ C ∧ ∀ x ∈ (Y j).X, (Y j).point x ∈ K) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ f : Pt → ℝ, Continuous f →
      _root_.CauchySeq (fun j => count (Y (u j)) f) := by
  letI := isCompact_iff_compactSpace.mp hk
  let g := TopologicalSpace.denseSeq C(K,ℝ)
  let D (i : ℕ) := Set.Icc (-(C*‖g i‖)) (C*‖g i‖)
  let a (j i : ℕ) : D i := ⟨count (Y j) (ext K (g i)),abs_le.mp
    (absolute _ (h j).1 (norm_nonneg _) fun x hx => by
      rw [ext,dif_pos ((h j).2 x hx),← Real.norm_eq_abs]
      exact (g i).norm_coe_le_norm _)⟩
  letI : ∀ i, CompactSpace (D i) := fun _ => isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨b,_,u,hu,ht⟩ := isCompact_univ.tendsto_subseq (x := a) fun _ => Set.mem_univ _
  refine ⟨u,hu,fun f hf => Metric.cauchySeq_iff.mpr ?_⟩
  intro δ hd
  let F : C(K,ℝ) := ⟨fun x => f x,hf.comp continuous_subtype_val⟩
  obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq C(K,ℝ)).exists_dist_lt F
    (show 0 < δ/3/C by positivity)
  have h₁ (j) : dist (count (Y j) f) (count (Y j) (ext K (g i))) ≤ δ/3 := by
    rw [Real.dist_eq,show count (Y j) f - count (Y j) (ext K (g i)) =
        count (Y j) (fun p => f p - ext K (g i) p) by
      simp only [count,Finset.sum_sub_distrib,mul_sub]]
    have hb := absolute (Y j) (f := fun p => f p - ext K (g i) p) (h j).1
      (by positivity : 0 ≤ δ/3/C) (fun x hx => by
        change |f ((Y j).point x) - ext K (g i) ((Y j).point x)| ≤ δ/3/C
        rw [ext,dif_pos ((h j).2 x hx),← Real.dist_eq]
        exact (ContinuousMap.dist_apply_le_dist (f := F) (g := g i) ⟨_,(h j).2 x hx⟩).trans hi.le)
    exact hb.trans_eq (mul_div_cancel₀ _ hc.ne')
  have ht' := (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have hseq : _root_.CauchySeq (fun n => count (Y (u n)) (ext K (g i))) := ht'.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hseq _ (show 0 < δ/3 by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (count (Y (u m)) (ext K (g i)))
    (count (Y (u n)) (ext K (g i))) _)
  rw [dist_comm _ (count (Y (u n)) f)]
  linarith only [h₁ (u m),h₁ (u n),hN m hm n hn]

end Count

end PlanarLJ.Cap
