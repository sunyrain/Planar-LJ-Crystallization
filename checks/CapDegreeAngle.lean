import CapDegreeSeparation
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Degree

open Real

def ray (x y : Pt) : ℂ := ⟨(csub y x).1,(csub y x).2⟩

private theorem ray_length {x y : Pt} (h : 0.96 ≤ d2 y x) :
    0.979 ≤ ‖ray x y‖ := by
  have he : ‖ray x y‖^2 = d2 y x := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  nlinarith only [he,h,norm_nonneg (ray x y)]

private theorem projection (x y v : Pt) :
    ‖ray x y‖ * ‖ray x v‖ * cos ((ray x y).arg - (ray x v).arg) = sideTest y v x := by
  have he (a b : ℂ) : ‖a‖ * ‖b‖ * cos (a.arg - b.arg) = a.re*b.re + a.im*b.im := by
    rw [cos_sub,← Complex.norm_mul_cos_arg a,← Complex.norm_mul_cos_arg b,
      ← Complex.norm_mul_sin_arg a,← Complex.norm_mul_sin_arg b]
    ring
  exact he _ _

theorem cosine {X : Config ℝ} {x y z v w : Pt}
    (hw : Wide X) (h : GoodTriple X x y z) (g : GoodTriple X x v w) (hn : y ≠ v) :
    cos ((ray x y).arg - (ray x v).arg) < 0.595 := by
  have hp := mul_le_mul (ray_length (first_side h).1) (ray_length (first_side g).1)
    (by norm_num) (norm_nonneg _)
  by_contra! hc
  have he := mul_le_mul hp hc (by norm_num) (by positivity)
  rw [projection] at he
  linarith only [he,start_gap hw h g hn]

private theorem step {a : ℝ} (ha : 0 ≤ a) (hc : cos a < 0.595) : 0.9 < a := by
  by_contra! hu
  linarith only [pow_le_pow_left₀ ha hu 2,one_sub_sq_div_two_le_cos (x := a),hc]

/-- Start at a least argument. Separation across the cut forces all
arguments into the first six half-open intervals of width 0.9. -/
theorem six {ι : Type} (A : Finset ι) (f : ι → ℂ)
    (hc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → cos ((f i).arg - (f j).arg) < 0.595) :
    A.card ≤ 6 := by
  rcases A.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨m,hm,hmin⟩ := A.exists_min_image (fun i => (f i).arg) hn
  let u (i : ι) := ((f i).arg - (f m).arg) * 10 / 9
  have hu (i : ι) (hi : i ∈ A) : 0 ≤ u i :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (hmin i hi)) (by norm_num)) (by norm_num)
  have hs (i : ι) (hi : i ∈ A) : u i < 6 := by
    by_cases he : i = m
    · subst i
      norm_num [u]
    have hx : 0 ≤ 2*π - ((f i).arg - (f m).arg) := by
      linarith only [Complex.neg_pi_lt_arg (f m),Complex.arg_le_pi (f i)]
    have hp := step hx (by rw [cos_two_pi_sub]; exact hc i hi m hm he)
    unfold u
    linarith only [hp,pi_lt_d2]
  apply le_trans _ (Finset.card_range 6).le
  apply Finset.card_le_card_of_injOn (fun i => ⌊u i⌋₊)
  · intro i hi
    exact Finset.mem_range.mpr ((Nat.floor_lt (hu i hi)).mpr (by simpa using hs i hi))
  intro i hi j hj he
  have hi₁ := Nat.floor_le (hu i hi)
  have hi₂ := Nat.lt_floor_add_one (u i)
  have hj₁ := Nat.floor_le (hu j hj)
  have hj₂ := Nat.lt_floor_add_one (u j)
  change ⌊u i⌋₊ = ⌊u j⌋₊ at he
  rw [he] at hi₁ hi₂
  have hl : u j - u i < 1 := by linarith only [hi₁,hj₂]
  have hr : u i - u j < 1 := by linarith only [hj₁,hi₂]
  unfold u at hl hr
  by_contra hne
  rcases le_total (f i).arg (f j).arg with h|h
  · linarith only [hl,step (sub_nonneg.mpr h) (hc j hj i hi (Ne.symm hne))]
  linarith only [hr,step (sub_nonneg.mpr h) (hc i hi j hj hne)]

end Degree
end PlanarLJ.Cap
