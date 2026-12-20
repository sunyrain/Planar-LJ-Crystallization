import CapEnergyRampBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical


variable {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {P : Measure Pt} [IsFiniteMeasure P]

namespace Ramp

def complement (χ : Cut) : Cut where
  f x := 1 - χ.f x
  L := χ.L
  nonneg := χ.nonneg
  range x := ⟨sub_nonneg.mpr (χ.range x).2,sub_le_self _ (χ.range x).1⟩
  lip x y := by rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact χ.lip x y

def full : Cut where
  f _ := 1
  L := 0
  nonneg := le_rfl
  range _ := ⟨zero_le_one,le_rfl⟩
  lip _ _ := by simp

theorem affine (Z : Layer) (B : Bulk ℝ) {f g : Pt → ℝ} (a b : ℝ)
    (hf : ∀ x ∈ Z.X, f (Z.point x) = a * g (Z.point x) - b) :
    Z.testEnergy B f = a * Z.testEnergy B g - b * Z.testEnergy B (fun _ => 1) := by
  let u (x : Pt) := vsum Z.X (pair B x)/2 - eStar B
  have hh : vsum Z.X (fun x => f (Z.point x) * u x) =
      vsum Z.X (fun x => a * (g (Z.point x) * u x) - b * (1 * u x)) := by
    apply vsumCongr
    intro x hx
    rw [hf x hx]
    ring
  unfold Layer.testEnergy
  rw [hh,sumSub,sum_mul,sum_mul]
  unfold u
  ring

end Ramp

variable (hy : Confined B h Y e)
  (hup : ∀ (χ : Cut) {A : Set Pt}, IsCompact A →
    (∀ᶠ j in atTop, ∀ x ∈ (Y j).X, (Y j).point x ∉ A → χ.f ((Y j).point x) = 0) →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (Y j).testEnergy B χ.f ≤ P.real A + δ)
  (ht : Tendsto (fun j => (Y j).testEnergy B (fun _ => 1)) atTop (𝓝 (P.real Set.univ)))

include hy hup

/-- A finite split into ramps costs at most one extra copy of the total mass. -/
private theorem ramp_upper (χ : Cut) {a : ℝ} (ha : (∫ x, χ.f x ∂P) < a) :
    ∀ᶠ j in atTop, (Y j).testEnergy B χ.f < a := by
  let δ := (a - ∫ x, χ.f x ∂P)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr ha)
  obtain ⟨k,hk⟩ := exists_nat_gt (P.real Set.univ / δ)
  have hp : (0:ℝ) < k := (div_nonneg measureReal_nonneg hd.le).trans_lt hk
  have hus : ∀ᶠ j in atTop, ∀ i ∈ Finset.range k,
      (Y j).testEnergy B (Ramp.slice χ k i).f ≤ P.real (Ramp.level B χ k i) + δ := by
    apply (Finset.eventually_all _).mpr
    intro i _
    refine hup _ (Ramp.compact_level _ _ _ _) ?_ δ hd
    filter_upwards [Ramp.confined hy] with j hj
    intro x hx he
    exact Ramp.clip_zero (sub_nonpos.mpr (not_le.mp (fun hl => he ⟨hj x hx,hl⟩)).le)
  filter_upwards [hus] with j hj
  have hs := Finset.sum_le_sum hj
  rw [Ramp.split,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hm := (div_lt_iff₀ hd).mp hk
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold δ at hm hs
  linarith only [hs,hm,Ramp.mass P B χ k]

include ht

/-- Complementary cutoffs give both inequalities, with no variation
bound on the signed site energies. -/
theorem energy_cut_limit (χ : Cut) :
    Tendsto (fun j => (Y j).testEnergy B χ.f) atTop (𝓝 (∫ x, χ.f x ∂P)) := by
  refine tendsto_order.mpr ⟨?_,fun _ ha => ramp_upper hy hup χ ha⟩
  intro a ha
  let δ := ((∫ x, χ.f x ∂P) - a)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr ha)
  have hi : (∫ x, (Ramp.complement χ).f x ∂P) = P.real Set.univ - ∫ x, χ.f x ∂P := by
    change (∫ x, 1 - χ.f x ∂P) = _
    rw [integral_sub (integrable_const _) (Ramp.integrable P χ),integral_const,
      smul_eq_mul,mul_one]
  have hc := ramp_upper hy hup (Ramp.complement χ)
    (show (∫ x, (Ramp.complement χ).f x ∂P) < P.real Set.univ - (∫ x, χ.f x ∂P) + δ by
      rw [hi]; exact lt_add_of_pos_right _ hd)
  filter_upwards [ht.eventually_const_lt (sub_lt_self _ hd),hc] with j hj hv
  have he := Ramp.affine (Y j) B (f := (Ramp.complement χ).f) (g := χ.f) (-1) (-1)
    (fun x _ => by change 1 - χ.f _ = _; ring)
  unfold δ at hv hj
  linarith only [he,hv,hj]

theorem wall_domain : ∀ᵐ x ∂P, x ∈ Ramp.domain B := by
  rw [ae_iff]
  change P (Ramp.domain B)ᶜ = 0
  rw [← measureReal_eq_zero_iff,measureReal_compl (Ramp.compact_domain B).measurableSet]
  have he : P.real (Ramp.domain B) ≤ P.real Set.univ :=
    measureReal_mono (Set.subset_univ _)
  apply sub_eq_zero.mpr
  refine le_antisymm ?_ he
  by_contra! hh
  let δ := (P.real Set.univ - P.real (Ramp.domain B))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hh)
  have hu := hup Ramp.full (Ramp.compact_domain B)
    ((Ramp.confined hy).mono (fun _ hj x hx he => (he (hj x hx)).elim)) δ hd
  obtain ⟨j,hj,hu'⟩ := ((ht.eventually_const_lt (sub_lt_self _ hd)).and hu).exists
  change (Y j).testEnergy B (fun _ => 1) ≤ _ at hu'
  unfold δ at hj hu'
  linarith only [hj,hu']

/-- The limit measure is carried by the same compact ball as the samples.
An affine change on this ball handles all real-valued Lipschitz tests. -/
theorem energy_lip_limit {f : Pt → ℝ} {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * dist x y) :
    Tendsto (fun j => (Y j).testEnergy B f) atTop (𝓝 (∫ x, f x ∂P)) := by
  have hh : ∀ x y, |f x - f y| ≤ |L| * dist x y :=
    fun x y => (hf x y).trans (mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg)
  have hl : LipschitzWith ⟨|L|,abs_nonneg _⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hh x y
  obtain ⟨C,hC⟩ := (Ramp.compact_domain B).exists_bound_of_continuousOn hl.continuous.continuousOn
  let M := |C| + 1
  have hm : 0 < M := by unfold M; positivity
  have ha : 0 < 2*M := by positivity
  let χ := Ramp.clipped (fun x => (f x + M)/(2*M)) (div_nonneg (abs_nonneg L) ha.le) (by
    intro x y
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos ha,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hh x y) ha.le)
  have eq (x : Pt) (hx : x ∈ Ramp.domain B) : f x = 2*M * χ.f x - M := by
    have hc := hC x hx
    rw [Real.norm_eq_abs] at hc
    have ht : |f x| ≤ M := hc.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    have hn := abs_le.mp ht
    change f x = 2*M * Ramp.clip ((f x + M)/(2*M)) - M
    rw [Ramp.clip_id (div_nonneg (by linarith only [hn]) ha.le)
      ((div_le_one ha).mpr (by linarith only [hn])),mul_div_cancel₀ _ ha.ne',add_sub_cancel_right]
  have hi : (∫ x, f x ∂P) = 2*M * (∫ x, χ.f x ∂P) - M * P.real Set.univ := by
    have he : f =ᵐ[P] fun x => 2*M * χ.f x - M :=
      (wall_domain hy hup ht).mono eq
    rw [integral_congr_ae he,integral_sub ((Ramp.integrable P χ).const_mul _)
      (integrable_const _),integral_const_mul,integral_const,smul_eq_mul,mul_comm (P.real Set.univ) M]
  rw [hi]
  apply (((energy_cut_limit hy hup ht χ).const_mul (2*M)).sub (ht.const_mul M)).congr'
  filter_upwards [Ramp.confined hy] with j hj
  exact (Ramp.affine (Y j) B (f := f) (g := χ.f) (2*M) M (fun x hx => eq _ (hj x hx))).symm

theorem energy_limit {f : Pt → ℝ} {L : NNReal} (hf : LipschitzWith L f) :
    Tendsto (fun j => (Y j).testEnergy B f) atTop (𝓝 (∫ x, f x ∂P)) := by
  apply energy_lip_limit hy hup ht (L := (L:ℝ))
  intro x y
  simpa only [Real.dist_eq] using hf.dist_le_mul x y

end PlanarLJ.Cap.Count
