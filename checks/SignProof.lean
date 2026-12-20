import SignProofGuide
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {K : Kernel} {p : ProfileJet}

namespace SignLaw

variable (h : SignLaw B K p) (hi : SignInputs B p)
include h hi

/-- The Poisson argument for the origin uses only frequencies ≥ 1/2,
where the sign is independent of the small-frequency derivative check. -/
theorem endpoints : K.V B 0 = 0 ∧ K.H B 0 = -2*eStar B - 6*Dcost := by
  apply origin_values h.bulk (K.poisson h.bulk) (fun _ => h.outer hi)
    (fun _ => Short.short_sign h hi) (fun _ hs => h.spectral_away hi (by linarith))
  · have hf := h.contacts.first.1
    have hv := (h.contacts.dual 1 ⟨1,by norm_num,by decide⟩ le_rfl).1
    rw [direct,mul_eq_zero] at hf
    rw [weightedDual,mul_eq_zero] at hv
    exact ⟨(sub_eq_zero.mp (hf.resolve_left (Real.exp_pos _).ne')).symm,
      hv.resolve_left (Real.exp_pos _).ne'⟩
  · intro x hl hx
    have hn := lattice_node h.bulk hl
    have hf := (h.contacts.directSide _ hn hx).1
    have hv := (h.contacts.dual _ hn (by linarith)).1
    rw [direct,zero_add,mul_eq_zero] at hf
    rw [weightedDual,mul_eq_zero] at hv
    exact ⟨(sub_eq_zero.mp (hf.resolve_left (Real.exp_pos _).ne')).symm,
      hv.resolve_left (Real.exp_pos _).ne'⟩

theorem spectral {s : ℝ} (hs : 0 ≤ s) : 0 ≤ K.V B s := by
  rcases le_total (1/50) s with hs' | hs'
  · exact h.spectral_away hi hs'
  have hc : ContinuousOn (gapNorm B K true false) (Set.Icc 0 (1/50)) := by
    have hv := (K.reverse h.bulk).scalar_cont.mono
      (Set.Icc_subset_Ici_self (a := (0:ℝ)) (b := 1/50))
    unfold gapNorm weightedDual
    simp only [if_true,Bool.false_eq_true,if_false,sub_zero]
    exact ((show Continuous (fun s => Real.exp (rate*s)) by fun_prop).continuousOn.mul hv).div_const _
  have hm : MonotoneOn (gapNorm B K true false) (Set.Icc 0 (1/50)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      exact fun _ hx => (h.first _ _ hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(h.first _ _ hx.1).deriv]
      exact hi.initial _ hx.1 (by linarith [hx.2])
  have hn := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs,hs'⟩ hs
  simp only [gapNorm,Bool.false_eq_true,if_false,if_true,sub_zero,
    weightedDual,(h.endpoints hi).1,mul_zero,zero_div] at hn
  rw [le_div_iff₀ (unit_pos h.bulk),zero_mul] at hn
  exact nonneg_of_mul_nonneg_right hn (Real.exp_pos _)

def data : KernelData B where
  H := K.H B
  W := physical B.b (K.V B)
  decay := (K.decay h.bulk).choose
  decay_pos := (K.decay h.bulk).choose_spec.1
  tail := (K.decay h.bulk).choose_spec.2
  integrable := (K.pair h.bulk).spectrum
  transform := by
    have hp := K.pair h.bulk
    exact inverse_cosine hp.cont hp.int hp.spectrum hp.forward
  endpoints := fun _ => ⟨by simp [physical,(h.endpoints hi).1],(h.endpoints hi).2⟩
  dual := fun _ hs => mul_nonneg h.bulk.1.le (h.spectral hi (by positivity))
  short := fun _ => Short.short_sign h hi
  overlap := fun _ => h.overlap hi
  far := fun _ => h.outer hi

theorem positive (X : Config ℝ) (a : Pt → ℝ) :
    0 ≤ quadratic X (fun x y => K.H B (d2 x y)) a :=
  (h.data hi).positive h.bulk X a

end SignLaw

theorem comparison_of_signs (hb : B.correct) (hc : ContactsAt B K)
    (hz : ∀ b c s, 0 < s → p b c 0 s = gapNorm B K b c s)
    (hd : ∀ b c j s, 0 < s → HasDerivAt (p b c j) (p b c (j+1) s) s)
    (h : SignInputs B p) : Nonempty (Comparison B Real.sqrt) :=
  ⟨((SignLaw.mk hb hc hz hd).data h).comparison hb⟩

end Interpolation

end PlanarLJ.Spectral
