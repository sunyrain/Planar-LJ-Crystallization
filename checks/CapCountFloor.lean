import CapCountBase
import CapTraceBoundary
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

open PlanarLJ.LocalEnergy Trace
variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {μ Λ : Measure Pt} {A : Set Pt}

def Paid (J : KernelData B) (Y : ℕ → Layer) : Prop :=
  ∀ χ : Cut, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    gamma * count (Y j) (fun p => χ.f p ^ 2) ≤ (Y j).rest J χ + δ

theorem gamma_pos : 0 < gamma := by norm_num [gamma]

theorem Limit.floor [IsFiniteMeasure Λ] (hl : Limit Y Λ) (hp : Paid J Y)
    (hk : IsCompact A) (χ : Cut) (hχ : ∀ x ∈ A, χ.f x = 1) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ j in atTop, gamma * Λ.real A ≤ (Y j).rest J χ + δ := by
  obtain ⟨f,hf,_,hf',hr⟩ := exists_continuous_one_zero_of_isCompact hk
    isClosed_empty (Set.disjoint_empty _)
  let g := fun p => f p * χ.f p ^ 2
  have hc : LipschitzWith ⟨χ.L,χ.nonneg⟩ χ.f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact χ.lip x y
  have hg : Continuous g := f.continuous.mul (hc.continuous.pow _)
  have hg' : HasCompactSupport g := hf'.mul_right
  have ht : Λ.real A ≤ ∫ p, g p ∂Λ := by
    rw [← integral_indicator_one hk.measurableSet]
    apply integral_mono ((integrable_const _).indicator hk.measurableSet)
      (hg.integrable_of_hasCompactSupport hg')
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      change (1:ℝ) ≤ f x * χ.f x ^ 2
      rw [show f x = 1 from hf hx,hχ x hx,one_pow,mul_one]
    rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (hr x).1 (sq_nonneg _)
  have hh : 0 < δ/2 := by positivity
  filter_upwards [hp χ _ hh, ((hl g hg hg').const_mul gamma).eventually
    (lt_mem_nhds (sub_lt_self _ hh))] with j hj hv
  have hu : count (Y j) g ≤ count (Y j) (fun p => χ.f p ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (Y j).pos.le
    exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_left (sq_nonneg _) (hr _).2
  linarith only [hj,hv,mul_le_mul_of_nonneg_left ht gamma_pos.le,
    mul_le_mul_of_nonneg_left hu gamma_pos.le]

/-- A restriction to the complement of the compact test set has the
same square densities there, even when its boundary carries mass. -/
theorem off_compact {c : Pt → ℝ} {z : Pt → Pt} {D : Set Pt}
    (he : Exterior c z D μ) (hk : IsCompact A) :
    Exterior c z A (μ.restrict Aᶜ) := by
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hk.measurableSet.compl] with x hx hA
  obtain ⟨_,V,rfl,hv,a,ha,hc,hd⟩ := hx
  refine ⟨hA,V,rfl,hv,a,ha,hc,hd.congr' ?_⟩
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hk.isClosed.isOpen_compl.mem_nhds hA)
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  have hx := (square_contained V s).trans ((Metric.closedBall_subset_closedBall hs.2.le).trans hu)
  rw [Measure.real,Measure.real,Measure.restrict_apply (square_closed V s).measurableSet,
    Set.inter_eq_self_of_subset_left hx]

end Count

end PlanarLJ.Cap
