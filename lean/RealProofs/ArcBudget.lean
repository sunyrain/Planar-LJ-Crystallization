import ArcDisjoint
open Real
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


private theorem overlap_point {l r a b : ℝ} (h₁ : l < r) (h₂ : a < b)
    (h₃ : l < b) (h₄ : a < r) : ∃ x, l < x ∧ x < r ∧ a < x ∧ x < b := by
  have hh : max l a < min r b := max_lt (lt_min h₁ h₃) (lt_min h₄ h₂)
  obtain ⟨x,hx,hy⟩ := exists_between hh
  exact ⟨x,(max_lt_iff.mp hx).1,(lt_min_iff.mp hy).1,(max_lt_iff.mp hx).2,(lt_min_iff.mp hy).2⟩

theorem arc_order {C : RingData} (hc : circleOK C = true) {X : Config ℝ}
    (hs : Sep 1 X) {x y : Pt} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (h₁ : arcLeft C x < arcRight C x) (h₂ : arcLeft C y < arcRight C y) :
    arcRight C x ≤ arcLeft C y ∨ arcRight C y ≤ arcLeft C x := by
  by_contra! hn
  obtain ⟨s,a,b,c,d⟩ := overlap_point h₁ h₂ hn.2 hn.1
  exact no_arc_overlap hc hs hx hy hne rfl a b c d

/-- The choice of arguments in (-π,π] ensures a nonempty arc cannot
extend beyond a whole turn from the beginning of another nonempty arc. -/
theorem arc_one_turn {C : RingData} (hc : circleOK C = true) {X : Config ℝ}
    (hs : Sep 1 X) {x y : Pt} (hx : x ∈ X) (hy : y ∈ X)
    (h₁ : arcLeft C x < arcRight C x) (h₂ : arcLeft C y < arcRight C y) :
    arcRight C y ≤ arcLeft C x+2*π := by
  by_cases hne : x = y
  · subst y
    unfold arcLeft arcRight
    linarith [(opening_bounds C (distance0 x)).2]
  have h₃ : arcLeft C y < arcRight C x + 2*π := by
    have ha : -π < theta x := Complex.neg_pi_lt_arg _
    have hb : theta y ≤ π := Complex.arg_le_pi _
    unfold arcLeft arcRight
    linarith [(opening_bounds C (distance0 x)).1,(opening_bounds C (distance0 y)).1]
  by_contra! hn
  obtain ⟨s,a,b,c,d⟩ := overlap_point h₂ (add_lt_add_right h₁ (2*π)) h₃ hn
  have he : alongCircle (realRad C.rad) (s-2*π) = alongCircle (realRad C.rad) s := by
    rw [show alongCircle (realRad C.rad) s =
        alongCircle (realRad C.rad) ((s-2*π)+2*π) from congrArg (alongCircle (realRad C.rad)) (sub_add_cancel _ _).symm]
    simp only [alongCircle,sin_add_two_pi,cos_add_two_pi]
  exact no_arc_overlap hc hs hx hy hne he (by linarith) (by linarith) a b

theorem circle_budget {C : RingData} (hc : circleOK C = true) {X : Config ℝ}
    (hs : Sep 1 X) :
    vsum X (fun x => massAt C (distance0 x) (theta x)) ≤ π*C.poly.a := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ x ∈ X, arcLeft C x < arcRight C x →
      a ≤ arcLeft C x ∧ arcRight C x ≤ a+2*π := by
    by_cases h : ∃ x ∈ X, arcLeft C x < arcRight C x
    · obtain ⟨z,hz,hp,hm⟩ := minSite X _ (arcLeft C) h
      exact ⟨_,fun x hx hx' => ⟨hm x hx hx',arc_one_turn hc hs hz hx hp hx'⟩⟩
    · exact ⟨0,fun x hx hx' => (h ⟨x,hx,hx'⟩).elim⟩
  have h := interval_budget (arcLeft C) (arcRight C) (prim C.poly) (prim_mono hc) hs.1
    (fun _ hx _ hy hne => arc_order hc hs hx hy hne) (by linarith [pi_pos] : a ≤ a+2*π) ha
  rw [prim_period] at h
  exact h.trans (by linarith)

theorem fixed_arc {C : RingData} (hc : circleOK C = true) (q : ℕ) :
    let p := arcMinor radialUnit radialUnit C q
    (↑(p.a+p.b+p.c+p.d:ℤ):ℝ) ≤ massAt C 1 0 := by
  have he : realRad radialUnit = 1 := by norm_num [realRad,radialUnit]
  have h := minor_sound hc (by norm_num : (1:ℝ) ≤ 1) he.le he.ge q 0
  dsimp only
  rw [cos_zero,Cubic.val] at h
  push_cast
  linarith only [h]

theorem charged_budget {cs : List RingData} (hc : cs.all circleOK = true)
    {Y : Config ℝ} (hs : Sep 1 (east::Y)) (qs : List ℕ) :
    1000000*vsum Y (fun x => allMass cs (distance0 x) (theta x)) ≤ (bill cs qs:ℝ) := by
  unfold allMass
  rw [sum_switch]
  induction cs generalizing qs with
  | nil => simp [vsum,bill]
  | cons C cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    have h := circle_budget hc.1 hs
    change massAt C (distance0 east) (theta east) +
       vsum Y (fun x => massAt C (distance0 x) (theta x)) ≤ _ at h
    have he : asComplex east = 1 := rfl
    rw [distance0,theta,he,norm_one,Complex.arg_one] at h
    have hp : 0 ≤ (C.poly.a:ℝ) := by
      have h₀ := hc.1
      simp only [circleOK,Bool.and_eq_true,decide_eq_true_eq] at h₀
      exact_mod_cast h₀.1.2
    have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hp
    have hf := fixed_arc hc.1 (qs.headD 0)
    dsimp only at hf
    push_cast at hf
    rw [bill]
    change 1000000*(vsum Y (fun x => massAt C (distance0 x) (theta x)) + vsum cs _) ≤ _
    push_cast
    linarith only [h,hf,hπ,ih hc.2 qs.tail]

end PlanarLJ.RealCheck
