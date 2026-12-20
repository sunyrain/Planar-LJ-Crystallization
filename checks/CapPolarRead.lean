import CapCountBase
import CapFan
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count.Polar
open Push Real Classical

variable {X : Config ℝ} {a b c n : Pt} {s : Sector} {M : Mesh} {α : ℝ}

def angle (a n b : Pt) := Fan.reading a (a+n) b

theorem direction_ne (hn : unit n) (a : Pt) : a ≠ a+n := by
  intro h
  have hh : n = 0 := add_left_cancel (h.symm.trans (add_zero a).symm)
  norm_num [hh,unit,norm2,dot] at hn

theorem arc (hn : unit n) (hb : a ≠ b) (hc : a ≠ c) :
    (↑(angle a n c - angle a n b) : Real.Angle) =
      ((Fan.quotient a b c).arg : Real.Angle) := by
  rw [angle,angle,Real.Angle.coe_sub,Fan.reading_angle (direction_ne hn a) hc,
    Fan.reading_angle (direction_ne hn a) hb,Fan.quotient,
    Complex.arg_div_coe_angle (Fan.ray_ne hc) (Fan.ray_ne hb)]
  abel

theorem period {t : ℝ} (h : (t : Real.Angle) = 0) (hl : -(2*π) < t) :
    t = 0 ∨ 2*π ≤ t := by
  obtain ⟨m,hm⟩ := Real.Angle.coe_eq_zero_iff.mp h
  rw [zsmul_eq_mul] at hm
  rcases lt_trichotomy m 0 with hm'|rfl|hm'
  · have h₀ : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith only [hm,hl,mul_le_mul_of_nonneg_right h₀ pi_pos.le]
  · left
    rw [← hm,Int.cast_zero,zero_mul]
  have h₀ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  right
  linarith only [hm,mul_le_mul_of_nonneg_right h₀ pi_pos.le]

theorem short_arg (hn : unit n) (hb : a ≠ b) (hc : a ≠ c)
    (h₀ : angle a n b ≤ angle a n c) (h₁ : angle a n c < angle a n b + π) :
    (Fan.quotient a b c).arg = angle a n c - angle a n b := by
  have hh := Complex.arg_mem_Ioc (Fan.quotient a b c)
  apply sub_eq_zero.mp
  exact (period (by rw [Real.Angle.coe_sub,arc hn hb hc,sub_self])
    (by linarith only [hh.1,h₁])).resolve_right (by linarith only [h₀,hh.2,pi_pos])

theorem same_ray (hn : unit n) (hb : a ≠ b) (hc : a ≠ c)
    (h : angle a n b = angle a n c) :
    turn a b c = 0 ∧ 0 ≤ dot (csub b a) (csub c a) := by
  have hs := short_arg hn hb hc h.le (by linarith only [h,pi_pos])
  rw [h,sub_self,Complex.arg_eq_zero_iff,Fan.quotient_im,Fan.quotient_re] at hs
  have hp := Complex.normSq_pos.mpr (Fan.ray_ne hb)
  exact ⟨(div_eq_zero_iff.mp hs.2).resolve_right hp.ne',
    by simpa only [zero_mul] using (le_div_iff₀ hp).mp hs.1⟩

theorem forward (hn : unit n) (hb : a ≠ b) (hc : a ≠ c)
    (h₀ : angle a n b < angle a n c) (h₁ : angle a n c < angle a n b + π) :
    leftOf a b c := by
  have hh := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₀) (by linarith only [h₁])
  rw [← short_arg hn hb hc h₀.le h₁,Complex.sin_arg,Fan.quotient_im] at hh
  have hp := norm_pos_iff.mpr (show Fan.quotient a b c ≠ 0 from
    div_ne_zero (Fan.ray_ne hc) (Fan.ray_ne hb))
  rw [div_pos_iff_of_pos_right hp,div_pos_iff_of_pos_right
    (Complex.normSq_pos.mpr (Fan.ray_ne hb))] at hh
  exact hh

theorem first (hn : unit n) (h : angle a n b < π) :
    0 ≤ cross n (csub b a) := by
  have hp := Complex.normSq_pos.mpr (Fan.ray_ne (direction_ne hn a))
  have h₀ : 0 ≤ (Fan.quotient a (a+n) b).arg := by
    simp only [angle,Fan.reading] at h
    split at h
    · assumption
    linarith only [h,Complex.neg_pi_lt_arg (Fan.quotient a (a+n) b)]
  rw [Complex.arg_nonneg_iff,Fan.quotient_im,le_div_iff₀ hp,zero_mul,turn] at h₀
  simpa [csub] using h₀

theorem second (hn : unit n) (h : π ≤ angle a n b) :
    cross n (csub b a) ≤ 0 := by
  by_contra! hh
  have hp : 0 < (Fan.quotient a (a+n) b).im := by
    rw [Fan.quotient_im]
    exact div_pos (by simpa [turn,csub] using hh)
      (Complex.normSq_pos.mpr (Fan.ray_ne (direction_ne hn a)))
  have hi := Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
  simp only [angle,Fan.reading,if_pos (Complex.arg_nonneg_iff.mpr hp.le)] at h
  exact hi.not_ge h

end PlanarLJ.Cap.Count.Polar
