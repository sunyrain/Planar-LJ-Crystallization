import CapBodyMove
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Body
open Smooth

open Classical
variable {K : Set Pt}

/-- The closed sixty-degree sector about the first coordinate axis. -/
def sector : Set Pt := {x | Real.sqrt 3 * |x.2| ≤ x.1}

theorem sector_closed : IsClosed sector := by
  unfold sector
  exact isClosed_le (by fun_prop) (by fun_prop)

def advance (x : Pt) := spin (Real.sqrt 3 / 2) x

private theorem hex : 4*(Real.sqrt 3 / 2)*(Real.sqrt 3 / 2) = 3 := by
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private theorem advance_eq : advance = rot ((1:ℝ)/2,Real.sqrt 3 / 2) := by
  funext x
  ext <;> simp only [advance,spin,rot] <;> ring

private theorem hex_unit : unit (((1:ℝ)/2,Real.sqrt 3 / 2) : Pt) := by
  simp only [unit,norm2,dot]
  linarith only [hex]

theorem advance_preserving : MeasurePreserving advance volume volume := by
  rw [advance_eq]
  exact rot_preserving hex_unit

theorem advance_three (x : Pt) : advance (advance (advance x)) = -x := spinThree hex x

private theorem advance_neg (x : Pt) : advance (-x) = -advance x := by
  ext <;> simp [advance,spin] <;> ring

private theorem difference (x : Pt) :
    (advance (advance x)).1 = (advance x).1-x.1 :=
  congrArg Prod.fst (spinSecond hex x)

theorem mem_sector (x : Pt) :
    x ∈ sector ↔ 0 ≤ (advance x).1 ∧ (advance (advance x)).1 ≤ 0 := by
  change Real.sqrt 3 * |x.2| ≤ x.1 ↔ _
  rw [← abs_of_nonneg (Real.sqrt_nonneg 3),← abs_mul,abs_le,difference]
  simp only [advance,spin]
  constructor <;> intro h <;> constructor <;> linarith only [h]

private theorem off_wall : ∀ᵐ x : Pt, x.1 ≠ 0 := by
  rw [ae_iff,show {x : Pt | ¬x.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)
    by ext x; simp]
  change (volume.prod volume) (_ ×ˢ _) = _
  rw [Measure.prod_prod,measure_singleton,zero_mul]

private def mark (x y : ℝ) := if 0 ≤ x ∧ y ≤ 0 then (1:ℝ) else 0

private theorem marked {a b d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (he : d = b-a) :
    mark b d + mark d (-a) + mark (-a) (-b) + mark (-b) (-d) +
      mark (-d) a + mark a b = 1 := by
  unfold mark
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with i|i <;>
    rcases lt_or_gt_of_ne hd with j|j <;>
      simp only [neg_nonneg,neg_nonpos,h.le,i.le,j.le,h.not_ge,i.not_ge,j.not_ge,
        and_true,and_false,ite_true,ite_false,add_zero,zero_add] <;>
      linarith only [h,i,j,he]

private def slice (k : ℕ) := advance^[k] ⁻¹' sector

private theorem slice_meas (k : ℕ) : MeasurableSet (slice k) :=
  sector_closed.measurableSet.preimage (advance_preserving.measurable.iterate _)

private theorem slice_value (k : ℕ) (x : Pt) :
    (slice k).indicator (fun _ => (1:ℝ)) x =
      mark (advance (advance^[k] x)).1 (advance (advance (advance^[k] x))).1 := by
  simp only [slice,Set.indicator_apply,Set.mem_preimage,mem_sector,mark]

/-- A single positive-to-negative transition in the six projected
coordinates, away from the three boundary lines. -/
theorem sector_count :
    ∀ᵐ x : Pt, (∑ i ∈ Finset.range 6, (advance^[i] ⁻¹' sector).indicator
      (fun _ => (1:ℝ)) x) = 1 := by
  have h := advance_preserving.quasiMeasurePreserving
  filter_upwards [off_wall,h.ae off_wall,h.ae (h.ae off_wall)] with x hx hy hz
  change (∑ i ∈ Finset.range 6, (slice i).indicator (fun _ => (1:ℝ)) x) = 1
  simp only [slice_value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    Function.iterate_succ_apply',Function.iterate_zero_apply,advance_three,advance_neg,
    Prod.fst_neg,neg_neg]
  exact marked hx hy hz (difference x)

private theorem slice_area (hs : Symmetric K) (k : ℕ) :
    volume.real (K ∩ slice k) = volume.real (K ∩ sector) := by
  have hK : advance ⁻¹' K = K := Set.ext hs
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : K ∩ slice (k+1) = advance ⁻¹' (K ∩ slice k) := by
      rw [Set.preimage_inter,hK,slice,slice,Function.iterate_succ,Set.preimage_comp]
    rw [hh,advance_eq,measureReal_def,rot_preimage hex_unit]
    exact ih

/-- Equal area of the six angular pieces. Boundary rays have zero
measure. No strict convexity or boundary differentiability is used. -/
theorem Symmetric.sector_area (hs : Symmetric K) (hf : volume K ≠ ⊤) :
    volume.real (K ∩ sector) = volume.real K / 6 := by
  let f (i : ℕ) := (slice i).indicator (fun _ => (1:ℝ))
  have hi (i : ℕ) : IntegrableOn (f i) K :=
    (integrableOn_const (C := (1:ℝ)) hf).indicator (slice_meas i)
  have he (i : ℕ) : (∫ x in K, f i x) = volume.real (K ∩ sector) := by
    rw [show f i = _ from rfl,setIntegral_indicator (slice_meas i),setIntegral_const,
      smul_eq_mul,mul_one,slice_area hs]
  have h : (∫ x in K, ∑ i ∈ Finset.range 6, f i x) = ∫ _ in K, (1:ℝ) :=
    integral_congr_ae (ae_restrict_of_ae sector_count)
  rw [integral_finset_sum _ (fun i _ => hi i),setIntegral_const] at h
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,smul_eq_mul,mul_one] at h
  norm_num at h
  linarith only [h]

end PlanarLJ.Cap.Body
