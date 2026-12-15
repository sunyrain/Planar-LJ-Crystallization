import WindowAudit.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! §3.2. Endpoint marking and Lebesgue area in the rescaled plane. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace WindowAudit
open Classical

def flagged (E : Finset Edge) (δ : ℝ) : Finset Edge :=
  E.filter (fun e => nearUnit e ∧ strained δ e)

def marked (B : Finset P) (E : Finset Edge) (δ : ℝ) : Finset P :=
  B ∪ ((flagged E δ).image Prod.fst ∪ (flagged E δ).image Prod.snd)

def strainSum (E : Finset Edge) : ℝ :=
  ∑ e ∈ E.filter nearUnit, (lengthE e - 1)^2

theorem strain_nonneg (E : Finset Edge) : 0 ≤ strainSum E :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem count_bound (B : Finset P) (E : Finset Edge) {δ : ℝ} (hδ : 0 < δ) :
    ((marked B E δ).card : ℝ) ≤ B.card + 2 / δ^2 * strainSum E := by
  have sub : flagged E δ ⊆ E.filter nearUnit := by
    intro e he
    obtain ⟨hs,hn,_⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs,hn⟩
  have cost : ((flagged E δ).card : ℝ) * δ^2 ≤ strainSum E := by
    calc
      _ = ∑ _e ∈ flagged E δ, δ^2 := by simp
      _ ≤ ∑ e ∈ flagged E δ, (lengthE e - 1)^2 := by
        refine Finset.sum_le_sum ?_
        intro e he
        have hh : δ < |lengthE e - 1| := (mem_filter.mp he).2.2
        simpa using pow_le_pow_left₀ hδ.le hh.le 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  have card : (marked B E δ).card ≤ B.card + ((flagged E δ).card + (flagged E δ).card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _)
  have h : ((flagged E δ).card : ℝ) ≤ strainSum E / δ^2 :=
    (le_div_iff₀ (by positivity)).mpr cost
  calc
    _ ≤ (B.card : ℝ) + ((flagged E δ).card + ((flagged E δ).card : ℝ)) := by exact_mod_cast card
    _ ≤ _ := by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith

def disk (a : P) (r : ℝ) : Set P := {p | d2 p a ≤ r^2}
def excluded (S : Finset P) (ε H : ℝ) : Set P :=
  ⋃ a ∈ S, disk (ε * a.1, ε * a.2) (ε*H)

/-- Exact area via the measure-preserving identification with the complex plane. -/
theorem disk_area {a : P} {r : ℝ} (hr : 0 ≤ r) :
    volume (disk a r) = ENNReal.ofReal (Real.pi*r^2) := by
  let f := Complex.measurableEquivRealProd.symm
  have h : disk a r = f ⁻¹' Metric.closedBall (f a) r := by
    ext p
    change d2 p a ≤ r^2 ↔ f p ∈ Metric.closedBall (f a) r
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [d2, sq, Complex.sub_re, Complex.sub_im, f,
      Complex.measurableEquivRealProd_symm_apply]
  have hm : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm
  rw [h, hm.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Complex.volume_closedBall, mul_comm Real.pi, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem excluded_le (S : Finset P) {ε H : ℝ} (he : 0 ≤ ε) (hH : 0 ≤ H) :
    volume (excluded S ε H) ≤ ENNReal.ofReal (Real.pi * (ε*H)^2 * S.card) := by
  refine (measure_biUnion_finset_le S (fun a : P => disk (ε*a.1,ε*a.2) (ε*H))).trans ?_
  calc
    _ ≤ ∑ _a ∈ S, ENNReal.ofReal (Real.pi * (ε * H)^2) :=
      Finset.sum_le_sum fun _ _ => (disk_area (mul_nonneg he hH)).le
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (p := Real.pi * (ε * H)^2) (q := (S.card : ℝ)) (by positivity),
                   ENNReal.ofReal_natCast]

/-- The only analytic input here is the indicated part of (5), after using εΔ = O(1). -/
theorem marked_area (B : Finset P) (E : Finset Edge) {ε H δ C : ℝ}
    (he : 0 < ε) (hH : 0 ≤ H) (hδ : 0 < δ)
    (budget : ε * (B.card + strainSum E) ≤ C) :
    volume (excluded (marked B E δ) ε H) ≤
      ENNReal.ofReal ((Real.pi*H^2*(1+2/δ^2)*C)*ε) := by
  have hc : ((marked B E δ).card : ℝ) ≤ (1 + 2/δ^2)*(B.card + strainSum E) := by
    apply (count_bound B E hδ).trans
    nlinarith [strain_nonneg E, show 0 ≤ 2/δ^2*(B.card : ℝ) by positivity]
  refine (excluded_le _ he.le hH).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ Real.pi * (ε*H)^2 * ((1+2/δ^2)*(B.card + strainSum E)) := by gcongr
    _ = Real.pi*H^2*(1+2/δ^2)* (ε * (B.card + strainSum E)) * ε := by ring
    _ ≤ _ := by gcongr

theorem marked_area_tends_to_zero (B : ℕ → Finset P) (E : ℕ → Finset Edge)
    (ε : ℕ → ℝ) {δ H C : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (hbudget : ∀ᶠ n in atTop, ε n * ((B n).card + strainSum (E n)) ≤ C) :
    Tendsto (fun n => volume (excluded (marked (B n) (E n) δ) (ε n) H)) atTop (𝓝 0) := by
  have hh := ENNReal.tendsto_ofReal (he.const_mul (Real.pi*H^2*(1+2/δ^2)*C))
  rw [mul_zero, ENNReal.ofReal_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hp,hbudget] with n hn hb
  exact marked_area (B n) (E n) hn hH hδ hb

end WindowAudit
