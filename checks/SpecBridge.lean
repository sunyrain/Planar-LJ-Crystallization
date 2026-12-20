import GaussKernel
import SpecShort
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def rate : ℝ := Real.pi * 0.34
def weightedDual (V : ℝ → ℝ) (s : ℝ) := Real.exp (rate*s)*V s

theorem unit_pos {B : Bulk ℝ} (hb : B.correct) : 0 < unitCost B := by
  have ha := hb.2.2.1
  have hb' := hb.2.2.2.1
  unfold unitCost eStar
  rw [neg_div,neg_mul_neg]
  positivity

theorem rate_range : 0 ≤ rate ∧ rate ≤ 2 := by
  unfold rate
  constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]

/-- Only the choice of the two frequency families and the interpolation
and enclosure tests are inputs. Fourier, dilation and decay follow from K. -/
structure Witness (B : Bulk ℝ) where
  K : Kernel
  dualNodes : Contacts (weightedDual (K.V B)) 1
  directNodes : Contacts (direct B (K.H B) rate 0) 2
  start : Start (weightedDual (K.V B)) (unitCost B)
  spec : Profile (weightedDual (K.V B)) (unitCost B) dualRows
  real : Profile (direct B (K.H B) rate 0) (unitCost B) directRows
  specTail : TailTest (weightedDual (K.V B)) (unitCost B)
  realTail : TailTest (direct B (K.H B) rate 0) (unitCost B)
  left : ValueTests (direct B (K.H B) rate Dcost) rate leftRows
  jet : JetTests (direct B (K.H B) rate Dcost) rate
  right : ValueTests (direct B (K.H B) rate Dcost) rate rightRows
  overlap : OverlapTests (direct B (K.H B) rate Dcost) rate

namespace Witness
variable {B : Bulk ℝ} (J : Witness B)

theorem far (hb : B.correct) {s : ℝ} (hs : (131/100:ℝ)^2 ≤ s) :
    J.K.H B s ≤ lj (alpha B) s := by
  have h : 0 ≤ direct B (J.K.H B) rate 0 s := by
    rcases le_total s (29/2) with h|h
    · apply profile_sign directRows_checked (by decide) marked_direct (by simpa using J.directNodes)
        (unit_pos hb) J.real
      norm_num [tick,Set.mem_Icc]
      constructor <;> linarith
    · exact tail_sign (unit_pos hb) J.realTail J.directNodes (by norm_num) h
  rw [direct,zero_add] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (Real.exp_pos _))

theorem short (hk : (0:ℝ) ≤ rate) {s : ℝ}
    (hs : (855/1000:ℝ)^2 ≤ s) (hs' : s ≤ (131/100:ℝ)^2) :
    36*penal Real.sqrt s ≤ Dcost + lj (alpha B) s - J.K.H B s :=
  le_of_mul_le_mul_left (short_test hk rate_range.2 J.left J.jet J.right hs hs') (Real.exp_pos _)

theorem dual_away (hb : B.correct) {s : ℝ} (hs : 1/1000 ≤ s) : 0 ≤ J.K.V B s := by
  have h : 0 ≤ weightedDual (J.K.V B) s := by
    rcases le_total s (29/2) with h|h
    · apply profile_sign dualRows_checked (by decide) marked_dual (by simpa using J.dualNodes)
        (unit_pos hb) J.spec
      norm_num [tick,Set.mem_Icc]
      constructor <;> linarith
    · exact tail_sign (unit_pos hb) J.specTail J.dualNodes (by norm_num) h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem normalized (hb : B.correct) :
    J.K.V B 0 = 0 ∧ J.K.H B 0 = -2*eStar B - 6*Dcost :=
  origin_values hb (J.K.poisson hb) (fun _ => J.far hb) (fun _ => J.short rate_range.1)
    (fun _ hs => J.dual_away hb (by linarith)) (by
      have hf := J.jet.1
      have hv := (J.dualNodes 1 ⟨1,by norm_num,by decide⟩ le_rfl).1
      rw [direct,mul_eq_zero] at hf
      rw [weightedDual,mul_eq_zero] at hv
      exact ⟨(sub_eq_zero.mp (hf.resolve_left (Real.exp_pos _).ne')).symm,
        hv.resolve_left (Real.exp_pos _).ne'⟩) (by
      intro p hl h
      have hn := lattice_node hb hl
      have hf := (J.directNodes _ hn h).1
      have hv := (J.dualNodes _ hn (by linarith)).1
      rw [direct,zero_add,mul_eq_zero] at hf
      rw [weightedDual,mul_eq_zero] at hv
      exact ⟨(sub_eq_zero.mp (hf.resolve_left (Real.exp_pos _).ne')).symm,
        hv.resolve_left (Real.exp_pos _).ne'⟩)

theorem dual_nonneg (hb : B.correct) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ J.K.V B s := by
  rcases le_total (1/1000) s with h|h
  · exact J.dual_away hb h
  have he : weightedDual (J.K.V B) 0 = 0 := by rw [weightedDual,(J.normalized hb).1,mul_zero]
  have hc : ContinuousOn (weightedDual (J.K.V B)) (Set.Icc 0 (1/1000)) :=
    (show Continuous (fun s => Real.exp (rate*s)) by fun_prop).continuousOn.mul
      ((J.K.reverse hb).scalar_cont.mono Set.Icc_subset_Ici_self)
  exact nonneg_of_mul_nonneg_right (start_sign (unit_pos hb) hc J.start he hs h) (Real.exp_pos _)

def data (hb : B.correct) : KernelData B where
  H := J.K.H B
  W := physical B.b (J.K.V B)
  decay := (J.K.decay hb).choose
  decay_pos := (J.K.decay hb).choose_spec.1
  tail := (J.K.decay hb).choose_spec.2
  integrable := (J.K.pair hb).spectrum
  transform := by
    have h := J.K.pair hb
    exact inverse_cosine h.cont h.int h.spectrum h.forward
  endpoints := fun _ => ⟨by simp [physical,(J.normalized hb).1], (J.normalized hb).2⟩
  dual := fun _ hs => mul_nonneg hb.1.le (J.dual_nonneg hb (by positivity))
  short := fun _ => J.short rate_range.1
  overlap := by
    intro s hs hs'
    have hh := le_of_mul_le_mul_left (overlap_test rate_range.1 J.overlap hs hs') (Real.exp_pos _)
    unfold direct at hh
    linarith only [hh]
  far := fun _ => J.far hb

theorem all_weights (hb : B.correct) (X : Config ℝ) (a : Pt → ℝ) :
    0 ≤ quadratic X (fun x y => J.K.H B (d2 x y)) a :=
  (J.data hb).positive hb X a

def comparison (hb : B.correct) : Comparison B Real.sqrt := (J.data hb).comparison hb

end Witness

end PlanarLJ.Spectral
