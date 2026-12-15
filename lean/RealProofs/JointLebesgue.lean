import LabelMeasure
open MeasureTheory Filter Topology Set PlanarLJ.Model
noncomputable section
namespace PlanarLJ.RealCheck
open Classical

def asComplex (x : Pt) : ℂ := ⟨x.1, x.2⟩

theorem complex_dist (v w : Pt) :
    ‖asComplex v - asComplex w‖ = Real.sqrt (d2 v w) := by
  simp [Complex.norm_def, Complex.normSq_apply, asComplex, d2, norm2, dot, csub]

private theorem rot_mul (v w : Pt) :
    asComplex (rot v w) = asComplex v * asComplex w := by
  apply Complex.ext <;> simp [asComplex, rot, add_comm]

def phase (u : Pt) := rot (rot u u) (rot (rot u u) (rot u u))

theorem phase_complex (u : Pt) : asComplex (phase u) = asComplex u ^ 6 := by
  simp only [phase, rot_mul]
  ring

def errorFn (n : ℕ) (p : Pt) (X : Config ℝ) (K : Pt → Prop) (u x : Pt) :=
  Real.sqrt (d2 (label Real.sqrt n p X x) (if K x then phase u else origin))

theorem error_regular {K : Pt → Prop} (hK : IsCompact {x | K x})
    (hcv : Convex ℝ {x | K x}) (n : ℕ) (p : Pt) (X : Config ℝ) (u : Pt) :
    Regular (errorFn n p X K u) := by
  obtain ⟨R,hR⟩ := compact_bound hK
  obtain ⟨D,hD⟩ := label_support n p X
  let V : Set Pt := {phase u, origin}
  have hv : V.Finite := by unfold V; exact (finite_singleton _).insert _
  obtain ⟨C,hC⟩ := (((label_values n p X).prod hv).image
    (fun t => |Real.sqrt (d2 t.1 t.2)|)).bddAbove
  refine ⟨⟨max R D, ?_⟩,⟨max 0 C, le_max_left _ _, ?_⟩, ?_⟩
  · intro x hx
    by_cases hm : K x
    · exact le_max_of_le_left (hR _ hm)
    · apply le_max_of_le_right
      apply hD
      intro he
      exact hx (by simp [errorFn, he, hm, origin, d2, norm2, dot, csub])
  · intro x
    apply le_max_of_le_right
    apply hC
    exact ⟨(label Real.sqrt n p X x, if K x then phase u else origin),
      ⟨mem_range_self x, by split <;> simp [V]⟩,rfl⟩
  · filter_upwards [stable_ae hcv, label_stable n p X] with x hx hl
    apply (continuousAt_const (y := errorFn n p X K u x)).congr_of_eventuallyEq
    filter_upwards [hx, hl] with y hy h
    change K y ↔ K x at hy
    simp only [errorFn, h, hy]

def L1Error (n : ℕ) (p : Pt) (X : Config ℝ) (K : Pt → Prop) (u : Pt) : ℝ :=
  ∫ x, ‖asComplex (label Real.sqrt n p X x) -
    (if K x then (asComplex u)^6 else (0:ℂ))‖

theorem error_limit {K : Pt → Prop} (hK : IsCompact {x | K x})
    (hcv : Convex ℝ {x | K x}) (n : ℕ) (p : Pt) (X : Config ℝ) (u : Pt) :
    Model.limit (quad (errorFn n p X K u)) (L1Error n p X K u) := by
  have he : L1Error n p X K u = ∫ x, errorFn n p X K u x := by
    unfold L1Error
    apply integral_congr_ae
    filter_upwards with x
    unfold errorFn
    by_cases h : K x
    · rw [if_pos h, if_pos h, ← phase_complex, complex_dist]
    · rw [if_neg h, if_neg h, ← complex_dist]
      rfl
  rw [he]
  exact quad_limit (error_regular hK hcv n p X u)

/-- Bounded continuous tests for empirical measures and the Lebesgue integral of the
complex modulus error for the labels. Both limits use precisely the same witnesses. -/
def JointLebesgue (B : Bulk ℝ) (S : Surface ℝ) (X : ℕ → Config ℝ)
    (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt) : Prop :=
  let K := crystal B Real.sqrt S.c S.A u
  (∀ φ : Pt → ℝ, (∃ C, ∀ x, |φ x| ≤ C) → Continuous φ →
    Tendsto (fun j => vsum (X (h j)) (fun x => φ (relocate Real.sqrt (h j) (p j) x)) / (h j : ℝ))
      atTop (𝓝 ((∫ x in {x | K x}, φ x) / B.b))) ∧
  Tendsto (fun j => L1Error (h j) (p j) (X (h j)) K u) atTop (𝓝 0)

theorem joint_iff (B : Bulk ℝ) (S : Surface ℝ) (X : ℕ → Config ℝ)
    (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt) :
    jointAlong B Real.sqrt S X h p u ↔ JointLebesgue B S X h p u := by
  obtain ⟨hc,hv⟩ := crystal_body B S u
  constructor
  · rintro ⟨hw,err,he,ha⟩
    constructor
    · intro φ hb ht
      have hφ := (test_iff φ).mpr ⟨hb,ht⟩
      obtain ⟨w,hw1,hw2⟩ := hw φ hφ
      have ew := tendsto_nhds_unique (limit_iff.mp hw1) (limit_iff.mp (weighted_limit hc hv hφ))
      simpa only [natR_real, ew] using limit_iff.mp hw2
    · have e : err = fun j => L1Error (h j) (p j) (X (h j)) (crystal B Real.sqrt S.c S.A u) u := by
        funext j
        exact tendsto_nhds_unique (limit_iff.mp (ha j)) (limit_iff.mp (error_limit hc hv _ _ _ u))
      rw [e] at he
      exact limit_iff.mp he
  · rintro ⟨hw,he⟩
    constructor
    · intro φ hφ
      obtain ⟨hb,ht⟩ := (test_iff φ).mp hφ
      refine ⟨_,weighted_limit hc hv hφ,limit_iff.mpr ?_⟩
      simpa only [natR_real] using hw φ hb ht
    · exact ⟨_, limit_iff.mpr he, fun j => error_limit hc hv _ _ _ u⟩

end PlanarLJ.RealCheck
