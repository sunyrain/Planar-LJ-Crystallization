import CapTiles
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {S : Surface ℝ} {X : ℕ → Config ℝ}
  {h : ℕ → ℕ} {p : ℕ → Pt} {u : Pt}

/-- A vanishing mesh and total uncovered area. No empirical limit
or equality of the masses of individual pieces is assumed. -/
structure Cover (B : Bulk ℝ) (X : ℕ → Config ℝ) (h : ℕ → ℕ) (p : ℕ → Pt) where
  a : ∀ j, Tiles B (h j) (p j) (X (h j))
  mesh : Tendsto (fun j => (a j).r) atTop (𝓝 0)
  missing : Tendsto (fun j => ∫ y, (a j).bad y) atTop (𝓝 0)

def mean (X : ℕ → Config ℝ) (h : ℕ → ℕ) (p : ℕ → Pt) (φ : Pt → ℝ) (j : ℕ) :=
  vsum (X (h j)) (fun x => φ (relocate Real.sqrt (h j) (p j) x)) / (h j : ℝ)

def Aligned (B : Bulk ℝ) (S : Surface ℝ) (X : ℕ → Config ℝ)
    (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt) :=
  Tendsto (fun j => L1Error (h j) (p j) (X (h j)) (crystal B Real.sqrt S.c S.A u) u)
    atTop (𝓝 0)

private theorem test_lower (hb : B.correct) (hu : unit u) (hx : ∀ n, admissible n (X n))
    (hi : Increasing h) (H : Cover B X h p) (hz : Aligned B S X h p u)
    {φ : Pt → ℝ} (hc : Continuous φ) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) C) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, (∫ y in {y | crystal B Real.sqrt S.c S.A u y}, φ y)/B.b <
      mean X h p φ j + d := by
  have hb' := hb.1
  obtain ⟨hK,hv⟩ := crystal_body B S u
  have hd' : 0 < d/2 := by positivity
  obtain ⟨r,hr,hm⟩ := Metric.mem_uniformity_dist.mp
    (hK.uniformContinuousAt_of_continuousAt φ (fun _ _ => hc.continuousAt)
      (Metric.dist_mem_uniformity hd'))
  unfold Aligned at hz
  have herr := (H.missing.add hz).const_mul C
  rw [add_zero,mul_zero] at herr
  filter_upwards [H.mesh.eventually_lt_const hr,
    herr.eventually_lt_const (mul_pos hb' hd'),eventually_ge_atTop 1] with j hj ht hj'
  have hn : 0 < (h j:ℝ) := by exact_mod_cast lt_of_lt_of_le hj' (grows hi j)
  have hbound := tile_bound (H.a j) (hx _).1 hK hv hu hc hC hφ hd' (by
    intro y hy z hyz
    have hh : dist (φ y) (φ z) < d/2 := hm (hyz.trans_lt hj) hy
    rw [Real.dist_eq] at hh
    linarith only [(abs_lt.mp hh).2])
  rw [sum_add,sumConst,(hx _).2,natR_real] at hbound
  have eq (s : ℝ) : B.b/(h j:ℝ) * (s + h j * (d/2)) =
      B.b * (s/(h j:ℝ) + d/2) := by field_simp
  rw [eq] at hbound
  apply (div_lt_iff₀ hb').mpr
  unfold mean
  linarith only [hbound,ht]

/-- Applying the same one-sided estimate to C+φ and C-φ uses up exactly
the available area b. The tests need not be uniformly continuous at infinity. -/
theorem occupation_of_tiles (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : ∀ n, admissible n (X n)) (hi : Increasing h)
    (H : Cover B X h p) (hz : Aligned B S X h p u) :
    Occupation B S X h p u := by
  intro φ hφ hc
  obtain ⟨C,hC⟩ := hφ
  have hC' : 0 ≤ 2*C := by linarith [abs_nonneg (φ origin),hC origin]
  have hvol := crystal_mass hb hs hu
  have hK := (crystal_body B S u).1
  have hφ' := hc.continuousOn.integrableOn_compact (μ := volume) hK
  have hc' : IntegrableOn (fun _ => C) {x | crystal B Real.sqrt S.c S.A u x} volume :=
    integrableOn_const hK.measure_lt_top.ne
  apply Metric.tendsto_nhds.mpr
  intro d hd
  have hl := test_lower hb hu hx hi H hz (φ := fun x => C+φ x)
    (continuous_const.add hc) hC' (by
      intro x
      constructor <;> linarith only [(abs_le.mp (hC x)).1,(abs_le.mp (hC x)).2]) hd
  have hr := test_lower hb hu hx hi H hz (φ := fun x => C-φ x)
    (continuous_const.sub hc) hC' (by
      intro x
      constructor <;> linarith only [(abs_le.mp (hC x)).1,(abs_le.mp (hC x)).2]) hd
  filter_upwards [hl,hr,eventually_ge_atTop 1] with j hl' hr' hj
  have hn : 0 < (h j:ℝ) := by exact_mod_cast lt_of_lt_of_le hj (grows hi j)
  unfold mean at hl' hr'
  rw [integral_add hc' hφ',setIntegral_const,hvol,smul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hb.1.ne',sum_add,sumConst,(hx _).2,natR_real,
    add_div,mul_div_cancel_left₀ _ hn.ne'] at hl'
  rw [integral_sub hc' hφ',setIntegral_const,hvol,smul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hb.1.ne',sumSub,sumConst,(hx _).2,natR_real,
    sub_div,mul_div_cancel_left₀ _ hn.ne'] at hr'
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hl',hr']

theorem joint_of_tiles (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : ∀ n, admissible n (X n)) (hi : Increasing h)
    (H : Cover B X h p) (hz : Aligned B S X h p u) :
    jointAlong B Real.sqrt S X h p u :=
  (joint_iff _ _ _ _ _ _).mpr ⟨occupation_of_tiles hb hs hu hx hi H hz,hz⟩

end PlanarLJ.Cap
