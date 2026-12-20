import CapStar
import CapBalance
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

/-- One normalized endpoint contribution. Rotate the test direction
instead of the neighbor vectors. Sites of zero weight can be omitted. -/
def SignedStar (b : ℝ) : Prop :=
  ∃ (k : ℕ) (q : Fin k ≃ Fin k) (p : Fin k → Pt) (s : Fin k → ℝ) (n : Pt),
    unit n ∧ (∀ i, bond origin (p i)) ∧
    (∀ i, (855/1000:ℝ)^2 ≤ d2 (p i) (p (q i))) ∧
    (∃ j, ∀ i, i ≠ j → forward n (p i) (p (q i))) ∧
    (∀ i, s (q i) = -s i) ∧ (∀ i, |s i| = 1) ∧
    b = (∑ i, s i * dot (p i) n)/2

theorem flux_bound (X : List (ℝ × ℝ)) (h : ∀ x ∈ X, 0 ≤ x.1 ∧ SignedStar x.2) :
    vsum X (fun x => x.1 * x.2) ≤ 1.02 * vsum X Prod.fst := by
  rw [← sum_mul]
  apply sumCompare
  intro x hx
  obtain ⟨hw,k,q,p,s,n,hn,hb,hd,ho,ha,hs,he⟩ := h x hx
  have hstar := (abs_le.mp (star_projection q p s n hn hb hd ho ha hs)).2
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hw

variable {ℓ Λ : Measure Pt} [IsFiniteMeasure ℓ] [IsFiniteMeasure Λ]

/-- The remaining lower-bound input. On each open set, approximate
the perimeter from below by flux tests. The endpoint replacement error
may tend to zero, so only the limits of the sums enter. The weights are
the mesh size times the test norms, with total limit bounded by Λ(U). -/
def FluxTests (ℓ Λ : Measure Pt) : Prop :=
  ∀ U : Set Pt, IsOpen U → ∀ r : ℝ, r < ℓ.real U →
    ∃ (X : ℕ → List (ℝ × ℝ)) (a b : ℝ), r ≤ a ∧ b ≤ Λ.real U ∧
      (∀ j, ∀ x ∈ X j, 0 ≤ x.1 ∧ SignedStar x.2) ∧
      Tendsto (fun j => vsum (X j) (fun x => x.1*x.2)) atTop (𝓝 a) ∧
      Tendsto (fun j => vsum (X j) Prod.fst) atTop (𝓝 b)

private theorem from_open {c : ℝ} (hc : 0 < c)
    (H : ∀ U : Set Pt, IsOpen U → ℓ.real U ≤ c * Λ.real U) (A : Set Pt) :
    ℓ.real A ≤ c * Λ.real A := by
  by_contra! h
  have ht : Λ A < ENNReal.ofReal (ℓ.real A / c) := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hc.le)]
    exact (lt_div_iff₀ hc).mpr (by rw [mul_comm]; exact h)
  obtain ⟨U,hau,hu,hU⟩ := A.exists_isOpen_lt_of_lt _ ht
  have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hU
  rw [ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hc.le)] at hlt
  have hh := (lt_div_iff₀ hc).mp hlt
  rw [mul_comm] at hh
  exact (not_lt_of_ge (H U hu)) (hh.trans_le (measureReal_mono hau))

theorem lower_of_flux (H : FluxTests ℓ Λ) (A : Set Pt) :
    ℓ.real A ≤ 1.02 * Λ.real A := by
  apply from_open (by norm_num) _ A
  intro U hu
  by_contra! hbig
  obtain ⟨r,hr,hr'⟩ := exists_between hbig
  obtain ⟨X,a,b,hra,hb,hx,ha,hl⟩ := H U hu r hr'
  have hle := le_of_tendsto_of_tendsto' ha (hl.const_mul 1.02) (fun j => flux_bound _ (hx j))
  linarith only [hr,hra,hb,hle]

open PlanarLJ.LocalEnergy

/-- Test the finite incomplete-site weights against the allocated costs.
The second limit can be strictly smaller than the total energy test. -/
def AtomicTests (Λ μ : Measure Pt) : Prop :=
  ∀ φ : Pt → ℝ, Continuous φ → (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) →
    ∃ (X : ℕ → List (ℝ × ℝ)) (b : ℝ), b ≤ (∫ x, φ x ∂μ) ∧
      (∀ j, ∀ x ∈ X j, 0 ≤ x.1 ∧ gamma ≤ x.2) ∧
      Tendsto (fun j => vsum (X j) Prod.fst) atTop (𝓝 (∫ x, φ x ∂Λ)) ∧
      Tendsto (fun j => vsum (X j) (fun x => x.1*x.2)) atTop (𝓝 b)

private theorem open_cutoff {U : Set Pt} (hu : IsOpen U) :
    ∃ f : ℕ → Pt → ℝ, (∀ j, Continuous (f j)) ∧
      (∀ j x, f j x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (U.indicator (1 : Pt → ℝ) x)) := by
  by_cases h : Uᶜ.Nonempty
  · refine ⟨fun j x => min 1 ((j:ℝ) * Metric.infDist x Uᶜ),
      fun _ => continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _)),
      fun _ _ => ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg),
        min_le_left _ _⟩,?_⟩
    intro x
    by_cases hx : x ∈ U
    · have hd := (hu.isClosed_compl.notMem_iff_infDist_pos h).mp (Set.notMem_compl_iff.mpr hx)
      rw [Set.indicator_of_mem hx, Pi.one_apply]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈1 / Metric.infDist x Uᶜ⌉₊] with j hj
      exact (min_eq_left ((div_le_iff₀ hd).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hj)))).symm
    · have hz := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hx)
      simp [hz,Set.indicator_of_notMem hx]
  · have he : U = Set.univ := Set.eq_univ_of_forall fun x => by
      by_contra hx
      exact h ⟨x,hx⟩
    subst U
    exact ⟨fun _ _ => 1,fun _ => continuous_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,
      fun _ => by simp⟩

theorem upper_of_atomic {μ : Measure Pt} [IsFiniteMeasure μ] (H : AtomicTests Λ μ)
    (A : Set Pt) : gamma * Λ.real A ≤ μ.real A := by
  have hg : 0 < gamma := by norm_num [gamma]
  rw [mul_comm,← le_div_iff₀ hg,div_eq_inv_mul]
  apply from_open (inv_pos.mpr hg) _ A
  intro U hu
  obtain ⟨f,hc,hb,ht⟩ := open_cutoff hu
  have lim (ν : Measure Pt) [IsFiniteMeasure ν] :
      Tendsto (fun j => ∫ x, f j x ∂ν) atTop (𝓝 (ν.real U)) := by
    rw [← integral_indicator_one hu.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (hc j).aestronglyMeasurable) (integrable_const _)
    · exact fun j => Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb j x).1]; exact (hb j x).2)
    · exact Eventually.of_forall ht
  rw [← div_eq_inv_mul,le_div_iff₀ hg,mul_comm]
  apply le_of_tendsto_of_tendsto' ((lim Λ).const_mul gamma) (lim μ)
  intro j
  obtain ⟨X,b,he,hx,hl,hr⟩ := H (f j) (hc j) (hb j)
  apply le_trans _ he
  apply le_of_tendsto_of_tendsto' (hl.const_mul gamma) hr
  intro i
  rw [← sum_mul]
  apply sumCompare
  intro x h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hx i x h).2 (hx i x h).1

/-- With the geometric test input, the local energy budget and the
exterior and interior bounds, (32) holds on every measurable set. -/
theorem density_of_flux {μ P T : Measure Pt} [IsFiniteMeasure μ]
    [IsFiniteMeasure P] [IsFiniteMeasure T] {M σ e : ℝ}
    (H : Charges μ P T) (he : μ.real Set.univ ≤ e)
    (geom : σ ≤ P.real Set.univ + M * T.real Set.univ / 12)
    (hM : M < 2) (h : e ≤ σ) (tests : FluxTests ℓ Λ)
    (upper : AtomicTests Λ μ)
    {A : Set Pt} (ha : MeasurableSet A) :
    50/51 * ℓ.real A ≤ Λ.real A ∧
      Λ.real A ≤ P.real A / PlanarLJ.LocalEnergy.gamma :=
  density_at_equality H he geom hM h (by norm_num [PlanarLJ.LocalEnergy.gamma])
    (fun A _ => lower_of_flux tests A) (fun A _ => upper_of_atomic upper A) ha

end PlanarLJ.Cap
