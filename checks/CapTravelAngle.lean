import CapSliceMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

def angle (q : Pt) := (Push.asComplex q).arg / 6

variable {p q : Pt}

theorem angle_measurable : Measurable angle := by
  have hc : Continuous Push.asComplex := by
    have he : Push.asComplex = fun y : Pt => (y.1 : ℂ) + (y.2 : ℂ) * Complex.I :=
      funext fun y => (Complex.re_add_im (Push.asComplex y)).symm
    rw [he]
    fun_prop
  exact (Complex.measurable_arg.comp hc.measurable).div_const _

theorem spin_angle (q : Pt) : spinAt (angle q) = Trace.root q := by
  ext <;> simp only [spinAt,angle,Trace.root,Push.xy,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem phase_angle (hp : unit p) : spinAt (6*angle p) = p := by
  have hr := Complex.norm_mul_cos_arg (Push.asComplex p)
  have hi := Complex.norm_mul_sin_arg (Push.asComplex p)
  rw [Window.asComplex_norm hp,one_mul] at hr hi
  rw [angle,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  exact Prod.ext hr hi

theorem chord_sq (u v : ℝ) :
    norm2 (spinAt (6*u) - spinAt (6*v)) = (2*sin (3*(u-v)))^2 := by
  have he := cos_two_mul' (3*(u-v))
  rw [show 2*(3*(u-v))=6*u-6*v by ring,cos_sub] at he
  simp only [norm2,dot,Prod.fst_sub,Prod.snd_sub,spinAt]
  linarith only [he,sin_sq_add_cos_sq (6*u),sin_sq_add_cos_sq (6*v),
    sin_sq_add_cos_sq (3*(u-v))]

theorem full_turn (u : ℝ) : spinAt (6*(u+π/3)) = spinAt (6*u) := by
  rw [show 6*(u+π/3) = 6*u + 2*π by ring]
  simp [spinAt]

private theorem turn_eq (h : Hex K) : moving K (π/3) = K := by
  have ht (x : Pt) : rot (spinAt (π/3)) x = spin (√3/2) x := by
    ext <;> simp only [spinAt,spin,rot,cos_pi_div_three,sin_pi_div_three] <;> ring
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [ht]
    exact (h.symmetric x).mpr hx
  intro hp
  have he := Rim.rot_axes (spin_unit (π/3)) p
  refine ⟨_,?_,he⟩
  apply (h.symmetric _).mp
  rwa [← ht,he]

theorem moving_turn (h : Hex K) (u : ℝ) : moving K (u+π/3) = moving K u := by
  rw [moving_add,turn_eq h]

theorem short_angles (h : Hex K) (hp : unit p) (hq : unit q) :
    ∃ u v : ℝ, moving K u = moving K (angle p) ∧ moving K v = moving K (angle q) ∧
      spinAt (6*u) = p ∧ spinAt (6*v) = q ∧ 3 * |u-v| ≤ π/2 := by
  have ha (x : Pt) : |angle x| ≤ π/6 := by
    unfold angle
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩) (by norm_num)
  obtain ⟨hl,hu⟩ := abs_le.mp (ha p)
  obtain ⟨hd,hr⟩ := abs_le.mp (ha q)
  by_cases hx : angle p+π/6 < angle q
  · refine ⟨_,_,moving_turn h (angle p),rfl,(full_turn _).trans (phase_angle hp),
      phase_angle hq,?_⟩
    rw [show (3:ℝ)*|angle p+π/3-angle q| = |3*(angle p+π/3-angle q)| by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]]
    exact abs_le.mpr ⟨by linarith only [hl,hr,pi_pos],by linarith only [hx]⟩
  by_cases hy : angle q+π/6 < angle p
  · refine ⟨_,_,rfl,moving_turn h (angle q),phase_angle hp,
      (full_turn _).trans (phase_angle hq),?_⟩
    rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ angle q+π/3-angle p by linarith only [hu,hd])]
    linarith only [hy]
  exact ⟨angle p,angle q,rfl,rfl,phase_angle hp,phase_angle hq,by
    have hb := abs_le.mpr (show -(π/6) ≤ angle p-angle q ∧ angle p-angle q ≤ π/6 by
      constructor <;> linarith only [hx,hy])
    linarith only [hb]⟩

end Travel

end PlanarLJ.Cap
