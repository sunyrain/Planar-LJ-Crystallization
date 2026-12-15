import GridBridge
open MeasureTheory Filter Topology Set PlanarLJ.Model
noncomputable section
namespace PlanarLJ.RealCheck

private theorem index_eq {x : ℝ} {k i j : ℕ}
    (hi : x ∈ window k i) (hj : x ∈ window k j) : i = j := by
  have lower {a b : ℕ} (ha : x ∈ window k a) (hb : x ∈ window k b) : b ≤ a := by
    by_contra! h
    have he : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
    have e := div_le_div_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)
    rw [add_div] at e
    exact (not_lt_of_ge (show base k a + 1 / (k:ℝ) ≤ base k b by unfold base; linarith))
      (lt_of_le_of_lt hb.1 ha.2)
  exact le_antisymm (lower hj hi) (lower hi hj)

private theorem hits {x : ℝ} {k : ℕ} (hk : 0 < k) (hx : |x| < (k:ℝ)) :
    ∃ i ∈ indices k, x ∈ window k i := by
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  have h0 : 0 ≤ (x + k) * k := mul_nonneg (by linarith) hkp.le
  refine ⟨⌊(x + k)*k⌋₊, Finset.mem_range.mpr ((Nat.floor_lt h0).mpr ?_), ?_⟩
  · push_cast
    nlinarith
  · constructor
    · unfold base
      exact sub_le_iff_le_add.mpr ((div_le_iff₀ hkp).mpr (Nat.floor_le h0))
    · have h := (lt_div_iff₀ hkp).mpr (Nat.lt_floor_add_one ((x + k)*k))
      rw [add_div] at h
      unfold base
      linarith

private theorem step_in {f : Pt → ℝ} {x : Pt} {k i j : ℕ}
    (hi : i ∈ indices k) (hj : j ∈ indices k) (h : x ∈ tile k i j) :
    step f k x = f (base k i, base k j) := by
  unfold step
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [Finset.sum_eq_single_of_mem j hj]
    · exact indicator_of_mem h _
    · intro m _ hm
      exact indicator_of_notMem (show x ∉ tile k i m from fun h' => hm (index_eq h'.2 h.2)) _
  · intro m _ hm
    exact Finset.sum_eq_zero fun n _ =>
      indicator_of_notMem (show x ∉ tile k m n from fun h' => hm (index_eq h'.1 h.1)) _

private theorem near {x : Pt} {k i j : ℕ} (h : x ∈ tile k i j) :
    dist x (base k i, base k j) < 1/(k:ℝ) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1.1),
    abs_of_nonneg (sub_nonneg.mpr h.2.1)]
  exact max_lt (by linarith [h.1.2]) (by linarith [h.2.2])

theorem step_limit (f : Pt → ℝ) {x : Pt} (hc : ContinuousAt f x) :
    Tendsto (fun k => step f k x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp hc ε he
  have grow : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, grow.eventually (eventually_gt_atTop |x.1|),
    grow.eventually (eventually_gt_atTop |x.2|),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with k hk hx hy hd'
  obtain ⟨i,hi,h1⟩ := hits hk hx
  obtain ⟨j,hj,h2⟩ := hits hk hy
  have ht : x ∈ tile k i j := ⟨h1,h2⟩
  rw [step_in hi hj ht]
  exact hδ (by rw [dist_comm]; exact (near ht).trans hd')

def Regular (f : Pt → ℝ) : Prop :=
  (∃ R : ℝ, ∀ x, f x ≠ 0 → dist x 0 ≤ R) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C) ∧
  (∀ᵐ x ∂volume, ContinuousAt f x)

private theorem step_bound {f : Pt → ℝ} {R C : ℝ}
    (hR : ∀ x, f x ≠ 0 → dist x 0 ≤ R) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (k : ℕ) (x : Pt) :
    ‖step f k x‖ ≤ (Metric.closedBall (0 : Pt) (R+1)).indicator (fun _ => C) x := by
  by_cases hs : step f k x = 0
  · rw [hs, norm_zero]
    exact indicator_nonneg (fun _ _ => hC) _
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst k; simp [step,indices] at hs)
  obtain ⟨i,hi,j,hj,ht⟩ : ∃ i ∈ indices k, ∃ j ∈ indices k, x ∈ tile k i j := by
    by_contra! h
    exact hs (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      indicator_of_notMem (h i hi j hj) _)
  rw [step_in hi hj ht] at hs ⊢
  have h1 : 1/(k:ℝ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
  have hm : x ∈ Metric.closedBall (0 : Pt) (R+1) := by
    apply Metric.mem_closedBall.mpr
    exact (dist_triangle x (base k i, base k j) 0).trans
      ((add_le_add ((near ht).le.trans h1) (hR _ hs)).trans_eq (add_comm _ _))
  rw [indicator_of_mem hm, Real.norm_eq_abs]
  exact hb _

theorem regular_integrable {f : Pt → ℝ} (h : Regular f) : Integrable f volume := by
  obtain ⟨⟨R,hR⟩, ⟨C,hC,hb⟩, hc⟩ := h
  have hint : Integrable ((Metric.closedBall (0 : Pt) (R+1)).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun k => step f k x) atTop (𝓝 (f x)) :=
    hc.mono fun _ h' => step_limit f h'
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop
            (fun k => (step_int f k).aestronglyMeasurable) hlim,
         hasFiniteIntegral_of_dominated_convergence (F := step f) hint.2
            (fun k => Eventually.of_forall (step_bound hR hC hb k)) hlim⟩

/-- The actual LJ mesh, including its growing box, converges to the Lebesgue integral. -/
theorem quad_limit {f : Pt → ℝ} (h : Regular f) :
    Model.limit (quad f) (∫ x, f x) := by
  obtain ⟨⟨R,hR⟩, ⟨C,hC,hb⟩, hc⟩ := h
  apply limit_iff.mpr
  have hint : Integrable ((Metric.closedBall (0 : Pt) (R+1)).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hh := tendsto_integral_of_dominated_convergence (μ := volume) (F := step f) (f := f) _
    (fun k => (step_int f k).aestronglyMeasurable) hint
    (fun k => Eventually.of_forall (step_bound hR hC hb k)) (hc.mono fun _ h' => step_limit f h')
  simpa only [integral_step] using hh

theorem quad_value {f : Pt → ℝ} (h : Regular f) {w : ℝ} (hw : Model.limit (quad f) w) :
    w = ∫ x, f x :=
  tendsto_nhds_unique (limit_iff.mp hw) (limit_iff.mp (quad_limit h))

end PlanarLJ.RealCheck
