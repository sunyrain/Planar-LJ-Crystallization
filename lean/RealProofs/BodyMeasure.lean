import GridConvergence
import Mathlib.Analysis.Convex.Measure
import LJ
open MeasureTheory Filter Topology Set PlanarLJ.Model
noncomputable section
namespace PlanarLJ.RealCheck

open PlanarLJ.Analysis

theorem distance_bounds (x y : Pt) :
    (dist x y)^2 ≤ d2 x y ∧ d2 x y ≤ 2 * (dist x y)^2 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [d2, norm2, dot, csub]
  rcases le_total |x.1 - y.1| |x.2 - y.2| with h | h
  · rw [max_eq_right h, sq_abs]
    have hl := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hl
    constructor <;> nlinarith [sq_nonneg (x.1 - y.1)]
  · rw [max_eq_left h, sq_abs]
    have hl := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,sq_abs] at hl
    constructor <;> nlinarith [sq_nonneg (x.2 - y.2)]

theorem test_iff (φ : Pt → ℝ) :
    test φ ↔ (∃ C : ℝ, ∀ x, |φ x| ≤ C) ∧ Continuous φ := by
  simp only [test, Model.close, abs_modR, continuous_iff_continuousAt]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := h x ε hε
    refine ⟨δ/2, by positivity, fun {y} hy => ?_⟩
    rw [Real.dist_eq]
    apply H
    have hu := (distance_bounds x y).2
    rw [dist_comm x y] at hu
    nlinarith [dist_nonneg (x := y) (y := x)]
  · intro h x ε hε
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (h x) ε hε
    refine ⟨δ,hδ, fun y hy => ?_⟩
    rw [← Real.dist_eq]
    apply H
    rw [dist_comm]
    nlinarith [(distance_bounds x y).1]

theorem convex_wulff (c : Pt → ℝ) : Convex ℝ {x | wulff c x} := by
  intro x hx y hy s t hs ht he
  rw [show s = 1-t by linarith]
  exact convexWulff hx hy ht (by linarith)

theorem compact_wulff (c : Pt → ℝ) : IsCompact {x | wulff c x} := by
  have hclosed : IsClosed {x | wulff c x} := by
    unfold wulff
    simp only [setOf_forall]
    refine isClosed_iInter fun ν => isClosed_iInter fun _ => ?_
    apply isClosed_le _ continuous_const
    exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  obtain ⟨r,hr⟩ := wulffBounded c
  apply (isCompact_closedBall (0:Pt) (|r|+1)).of_isClosed_subset hclosed
  intro x hx
  rw [Metric.mem_closedBall]
  have h := (distance_bounds x 0).1
  rw [show d2 x 0 = norm2 x by simp [d2,csub]] at h
  nlinarith [hr x hx, le_abs_self r, abs_nonneg r]

theorem crystal_body (B : Bulk ℝ) (S : Surface ℝ) (u : Pt) :
    IsCompact {x | crystal B Real.sqrt S.c S.A u x} ∧
    Convex ℝ {x | crystal B Real.sqrt S.c S.A u x} := by
  let T : Pt → Pt := fun w => scale (Real.sqrt (B.b / S.A)) (rot u w)
  have ht : Continuous T := by
    unfold T scale rot
    fun_prop
  constructor
  · rw [show {x | crystal B Real.sqrt S.c S.A u x} = T '' {w | wulff S.c w} by
          ext x; simp [crystal, eq_comm, T]]
    exact (compact_wulff _).image ht
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ s t hs ht' he
    refine ⟨s • v + t • w, convex_wulff _ hv hw hs ht' he, ?_⟩
    ext <;> simp [scale, rot] <;> ring

/-- Outside the null frontier, membership in a convex subset of the plane is locally constant. -/
theorem stable_ae {K : Set Pt} (h : Convex ℝ K) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x, y ∈ K ↔ x ∈ K := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have he : ∀ᵐ x ∂volume, x ∉ frontier K := by
    rw [ae_iff]
    simpa using h.addHaar_frontier volume
  filter_upwards [he] with x hx
  by_cases hm : x ∈ K
  · have h' : x ∈ interior K := by
      by_contra hn
      exact hx ⟨subset_closure hm,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp h'] with y hy
    exact iff_of_true hy hm
  · have h' : x ∈ interior Kᶜ := by
      rw [interior_compl]
      exact fun hc => hx ⟨hc, fun hi => hm (interior_subset hi)⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp h'] with y hy
    exact iff_of_false hy hm

theorem compact_bound {K : Set Pt} (h : IsCompact K) :
    ∃ R : ℝ, ∀ x ∈ K, dist x 0 ≤ R := by
  obtain ⟨R,hR⟩ := (h.image (continuous_id.dist (continuous_const (y := (0:Pt))))).bddAbove
  exact ⟨R, fun x hx => hR (mem_image_of_mem _ hx)⟩

theorem weighted_limit {K : Pt → Prop} (hK : IsCompact {x | K x})
    (hcv : Convex ℝ {x | K x}) {φ : Pt → ℝ} (ht : test φ) :
    Model.limit (quad (weighted K φ)) (∫ x in {x | K x}, φ x) := by
  classical
  obtain ⟨⟨C,hC⟩,hc⟩ := (test_iff φ).mp ht
  obtain ⟨R,hR⟩ := compact_bound hK
  have he : weighted K φ = {x | K x}.indicator φ := by
    ext x
    simp [weighted, indicator]
  rw [← integral_indicator hK.isClosed.measurableSet, ← he]
  apply quad_limit
  refine ⟨⟨R,fun x hx => hR x ?_⟩,⟨C,(abs_nonneg _).trans (hC 0), ?_⟩, ?_⟩
  · by_contra hn
    exact hx (by rw [he]; exact indicator_of_notMem hn _)
  · intro x
    unfold weighted
    split
    · exact hC x
    · simpa using (abs_nonneg _).trans (hC 0)
  · filter_upwards [stable_ae hcv] with x hx
    by_cases hm : K x
    · apply hc.continuousAt.congr_of_eventuallyEq
      filter_upwards [hx] with y hy
      exact if_pos (hy.mpr hm)
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hx] with y hy
      exact if_neg (mt hy.mp hm)

theorem area_is_volume {B : Bulk ℝ} {S : Surface ℝ} (hs : S.correct B Real.sqrt) :
    S.A = volume.real {x | wulff S.c x} := by
  have h : test (fun _ : Pt => (1:ℝ)) :=
    (test_iff _).mpr ⟨⟨1,fun _ => by simp⟩,continuous_const⟩
  have eq := tendsto_nhds_unique (limit_iff.mp hs.2.2.2)
    (limit_iff.mp (weighted_limit (compact_wulff S.c) (convex_wulff S.c) h))
  simpa [setIntegral_const] using eq

end PlanarLJ.RealCheck
