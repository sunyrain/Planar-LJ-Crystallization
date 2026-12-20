import CapFlux

noncomputable section
namespace PlanarLJ.Cap.Flux

/-- The spacing assumption in atomic coordinates. -/
def Spaced (X : Set ℂ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 855/1000 ≤ ‖b-a‖

def area2 (a b c : ℂ) : ℝ :=
  (b-a).re * (c-a).im - (b-a).im * (c-a).re

/-- A counterclockwise triangle with an empty open circumdisc.
No triangulation or resolution of cocircular ties is specified. -/
structure Face (X : Set ℂ) (a b c : ℂ) : Prop where
  first : a ∈ X
  second : b ∈ X
  third : c ∈ X
  ccw : 0 < area2 a b c
  circle : ∃ o : ℂ, ‖a-o‖ = ‖b-o‖ ∧ ‖a-o‖ = ‖c-o‖ ∧ ∀ d ∈ X, ‖a-o‖ ≤ ‖d-o‖

/-- The two edges following the distinguished base are short. -/
structure Ear (X : Set ℂ) (a b c : ℂ) : Prop extends Face X a b c where
  left : ‖c-b‖ < 112/100
  right : ‖a-c‖ < 112/100

variable {X : Set ℂ} {a b c d : ℂ}

theorem Face.rot (h : Face X a b c) : Face X b c a := by
  obtain ⟨o,hb,hc,he⟩ := h.circle
  have hr : area2 b c a = area2 a b c := by
    simp only [area2,Complex.sub_re,Complex.sub_im]
    ring
  exact ⟨h.second,h.third,h.first,hr.symm ▸ h.ccw,
    o,hb.symm.trans hc,hb.symm,fun d hd => hb.symm.le.trans (he d hd)⟩

theorem Face.ne (h : Face X a b c) : a ≠ b := by
  rintro rfl
  simpa [area2] using h.ccw

theorem Face.lower (h : Face X a b c) (hs : Spaced X) : 855/1000 ≤ ‖b-a‖ :=
  hs a h.first b h.second h.ne

theorem Ear.shorts (h : Ear X a b c) (hs : Spaced X) : Short (c-b) ∧ Short (a-c) :=
  ⟨⟨h.toFace.rot.lower hs,h.left.le⟩,⟨h.toFace.rot.rot.lower hs,h.right.le⟩⟩

private def angle (a b c : ℂ) : ℝ := ‖a-c‖^2 + ‖b-c‖^2 - ‖a-b‖^2
private def test (a b c d : ℂ) : ℝ := area2 a b c * angle a b d - area2 a b d * angle a b c

set_option maxHeartbeats 800000 in
private theorem circle_identity (a b c d o : ℂ) :
    test a b c d = 2*(area2 a b c * (‖d-o‖^2-‖a-o‖^2)
      - area2 a b d * (‖c-o‖^2-‖a-o‖^2) + area2 a d c * (‖a-o‖^2-‖b-o‖^2)) := by
  simp only [test,angle,area2,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

private theorem empty_test (h : Face X a b c) (hd : d ∈ X) : 0 ≤ test a b c d := by
  obtain ⟨o,hb,hc,he⟩ := h.circle
  have hp := pow_le_pow_left₀ (norm_nonneg _) (he d hd) 2
  rw [circle_identity a b c d o,← hb,← hc,sub_self,mul_zero,mul_zero,sub_zero,add_zero]
  exact mul_nonneg (by norm_num) (mul_nonneg h.ccw.le (sub_nonneg.mpr hp))

private theorem inside (h : Ear X a b c) (hl : 1584/1000 < ‖b-a‖) :
    angle a b c < 0 := by
  unfold angle
  rw [norm_sub_rev a b,norm_sub_rev b c]
  nlinarith only [pow_lt_pow_left₀ h.left (norm_nonneg _) (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ h.right (norm_nonneg _) (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ hl (by norm_num) (by decide : 2 ≠ 0)]

/-- Opposite short legs would put both third sites strictly inside
the diameter disc of a longer base, contradicting the empty circle. -/
theorem double_length (h : Ear X a b c) (h' : Ear X b a d) :
    ‖b-a‖ ≤ 1584/1000 := by
  by_contra! hl
  have hv := inside h' (by rwa [norm_sub_rev])
  have ht : area2 a b d = -area2 b a d := by
    simp only [area2,Complex.sub_re,Complex.sub_im]
    ring
  have he := empty_test h.toFace h'.third
  rw [test,ht,show angle a b d = angle b a d by
    unfold angle; rw [norm_sub_rev a b,add_comm]] at he
  linarith only [he,mul_neg_of_pos_of_neg h.ccw hv,
    mul_neg_of_pos_of_neg h'.ccw (inside h hl)]


private theorem acute (hs : Spaced X) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hca : c ≠ a) (hcb : c ≠ b) (hl : ‖a-b‖ < 112/100) : 0 < angle a b c := by
  unfold angle
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 855/1000) (hs c hc a ha hca) 2
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 855/1000) (hs c hc b hb hcb) 2
  linarith only [h₁,h₂,pow_lt_pow_left₀ hl (norm_nonneg _) (by decide : 2 ≠ 0)]

private theorem side_one (a b c d : ℂ) :
    area2 a b c * angle a c d = angle a c b * area2 a d c + test a b c d := by
  simp only [test,angle,area2,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

private theorem side_two (a b c d : ℂ) :
    area2 a b c * angle b c d = angle b c a * area2 d b c + test a b c d := by
  simp only [test,angle,area2,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

private theorem interior_identity (a b c d : ℂ) :
    2 * (area2 d b c * ‖d-a‖^2 + area2 a d c * ‖d-b‖^2 + area2 a b d * ‖d-c‖^2)
      = -test a b c d := by
  simp only [test,angle,area2,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

/-- Both short legs have empty closed diameter discs. Even at a
cocircular tie there is no other empty triangle on this side of the base.
The two positive area coordinates would place d inside abc. -/
theorem Ear.unique (h : Ear X a b c) (hs : Spaced X) (hd : Face X a b d) : c = d := by
  by_contra hn
  have he : test a b c d = 0 := by
    have hp := empty_test h.toFace hd.third
    have hm := empty_test hd h.third
    unfold test at *
    linarith only [hp,hm]
  have ac := acute hs h.first h.third h.second h.toFace.ne.symm h.toFace.rot.ne h.right
  have bc := acute hs h.second h.third h.first h.toFace.ne h.toFace.rot.rot.ne.symm
    (by rw [norm_sub_rev]; exact h.left)
  have ad := acute hs h.first h.third hd.third hd.rot.rot.ne (Ne.symm hn) h.right
  have bd := acute hs h.second h.third hd.third hd.rot.ne.symm (Ne.symm hn)
    (by rw [norm_sub_rev]; exact h.left)
  have h₁ : 0 < area2 a d c := by
    have hp := mul_pos h.ccw ad
    rw [side_one,he,add_zero] at hp
    exact pos_of_mul_pos_right hp ac.le
  have h₂ : 0 < area2 d b c := by
    have hp := mul_pos h.ccw bd
    rw [side_two,he,add_zero] at hp
    exact pos_of_mul_pos_right hp bc.le
  have hv := interior_identity a b c d
  rw [he,neg_zero] at hv
  have hl := hs c h.third d hd.third hn
  linarith only [hv,mul_nonneg h₂.le (sq_nonneg ‖d-a‖),mul_nonneg h₁.le (sq_nonneg ‖d-b‖),
    mul_pos hd.ccw (sq_pos_of_pos (by linarith : 0 < ‖d-c‖))]

end PlanarLJ.Cap.Flux
