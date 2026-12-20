import CapOptBase
import CapKnotGate
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Optimum
open Smooth

open Knothe Slice Quant
open scoped ContDiff

namespace Fill

variable {D E : Set Pt} {T R : Pt → Pt} {a : ℝ} {g f φ w : Pt → ℝ}

/-- Integrable lower bounds for distributional divergence, with the
integrability needed for adding fields. -/
structure Bound (T : Pt → Pt) (g : Pt → ℝ) : Prop where
  meas : Measurable T
  int : Integrable g
  deriv : ∀ {w}, Test w → Integrable (work T w)
  law : ∀ {w}, Test w → (∀ x, 0 ≤ w x) →
    (∫ p, g p * w p) + (∫ p, work T w p) ≤ 0

theorem Bound.add (h : Bound T g) (k : Bound R f) :
    Bound (fun p => T p + R p) (fun p => g p + f p) := by
  have he (w : Pt → ℝ) :
      work (fun p => T p + R p) w = fun p => work T w p + work R w p := by
    ext p
    simp only [work,diff,map_add]
  refine ⟨h.meas.add k.meas,h.int.add k.int,?_,?_⟩
  · intro w hw
    rw [he]
    exact (h.deriv hw).add (k.deriv hw)
  intro w hw hn
  simp_rw [add_mul,he]
  rw [integral_add (Push.Chain.int_test h.int hw) (Push.Chain.int_test k.int hw),
    integral_add (h.deriv hw) (k.deriv hw)]
  linarith only [h.law hw hn,k.law hw hn]

theorem Bound.weak (h : Bound T g) : Calibration.Weak T g := by
  intro w hw hn
  simp_rw [← work_eq,mul_comm (w _)]
  exact le_neg_iff_add_nonpos_right.mpr (h.law hw hn)

def scaled (T : Pt → Pt) (φ : Pt → ℝ) (p : Pt) : Pt := φ p • T p

def charge (D : Set Pt) (a : ℝ) (T : Pt → Pt) (φ : Pt → ℝ) (p : Pt) :=
  D.indicator (fun x => 2*a*φ x) p + work T φ p

private theorem int_scaled (h : Drives D a T) (hφ : Test φ) (hw : Test w) :
    Integrable (work (scaled T φ) w) := by
  apply (Push.Chain.int_test (h.integrable hw) hφ).congr
  filter_upwards with p
  simp only [work,scaled,diff,map_smul,smul_eq_mul,mul_comm]

/-- Multiplying a weakly driven field by a nonnegative cutoff costs
exactly the directional derivative of that cutoff. -/
theorem scaled_bound (hd : Source D) (h : Drives D a T)
    (hφ : Test φ) (hn : ∀ p, 0 ≤ φ p) :
    Bound (scaled T φ) (charge D a T φ) := by
  have hi : Integrable (charge D a T φ) :=
    ((hφ.integrable.const_mul (2*a)).indicator hd.meas).add (h.integrable hφ)
  refine ⟨hφ.smooth.continuous.measurable.smul h.measurable,hi,int_scaled h hφ,?_⟩
  intro w hw hp
  have hwφ : Test (fun p => φ p * w p) := ⟨hφ.smooth.mul hw.smooth,hφ.cpt.mul_right⟩
  have he (p : Pt) : work T (fun x => φ x * w x) p =
      work T φ p * w p + φ p * work T w p := by
    simpa only [work,zero_smul,add_zero] using
      (along_line hwφ p (T p)).unique ((along_line hφ p (T p)).mul (along_line hw p (T p)))
  apply le_trans _ (le_neg_iff_add_nonpos_right.mp (h.law hwφ (fun p => mul_nonneg (hn p) (hp p))))
  apply le_of_eq
  rw [← integral_add (Push.Chain.int_test hi hw) (int_scaled h hφ hw),
    ← integral_const_mul,← integral_indicator hd.meas,
    ← integral_add ((hwφ.integrable.const_mul (2*a)).indicator hd.meas) (h.integrable hwφ)]
  apply integral_congr_ae
  filter_upwards with p
  rw [he]
  by_cases hx : p ∈ D <;> simp [charge,hx,work,scaled,diff]
  ring

theorem charge_integral (hd : Source D) (hsub : D ⊆ E)
    (h : Drives D a T) (hφ : Test φ) :
    (∫ p in E, charge D a T φ p) =
      2*a*(∫ p in D, φ p) + (∫ p in E, work T φ p) := by
  unfold charge
  rw [integral_add ((hφ.integrable.const_mul (2*a)).indicator hd.meas).integrableOn
    (h.integrable hφ).integrableOn,setIntegral_indicator hd.meas,
    Set.inter_eq_right.mpr hsub,integral_const_mul]

end Fill

end PlanarLJ.Cap.Optimum
