import GaussSmall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

/-- Parameterize the oriented interval from 0 to t by y = t u.
No division by the distance to the node occurs in these integrals. -/
def phi (t : ℝ) : ℂ := ↑(Real.pi*t)*Complex.I
def phase (t x : ℝ) := Complex.exp (phi t*x)
def firstDiff (t x : ℝ) : ℂ :=
  ∫ u, phi t * phase (t*u) x ∂smallMeasure
def secondDiff (t x : ℝ) : ℂ :=
  ∫ u, (phi t)^2 * (1-(u:ℂ)) * phase (t*u) x ∂smallMeasure

theorem phase_deriv (t x u : ℝ) :
    HasDerivAt (fun v => phase (t*v) x) (phase (t*u) x*(phi t*x)) u := by
  have hh := ((((hasDerivAt_id' u).const_mul t).const_mul Real.pi).ofReal_comp.mul_const
    Complex.I).mul_const (x:ℂ)
  simpa [phase,phi] using hh.cexp

theorem first_identity (t x : ℝ) : (x:ℂ) * firstDiff t x = phase t x - 1 := by
  have he : (∫ u in (0:ℝ)..1, phase (t*u) x*(phi t*x)) =
      phase (t*1) x - phase (t*0) x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => phase (t*u) x)
      (fun u _ => phase_deriv t x u)
      (Continuous.intervalIntegrable (by unfold phase phi; fun_prop) _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,mul_one,mul_zero,
    show phase 0 x = 1 by simp [phase,phi]] at he
  rw [firstDiff,← integral_const_mul,← he]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by ring

theorem second_identity (t x : ℝ) :
    (x:ℂ)^2 * secondDiff t x = phase t x - 1 - phi t*x := by
  let q := phi t * x
  let f := fun u : ℝ => (1+q*(1-(u:ℂ)))*phase (t*u) x
  have he : (∫ u in (0:ℝ)..1, q^2*(1-(u:ℂ))*phase (t*u) x) = f 1 - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have hd := (((((hasDerivAt_id' u).ofReal_comp.const_sub 1).const_mul q).const_add 1)).mul
        (phase_deriv t x u)
      convert hd using 1
      simp only [Complex.ofReal_one]
      unfold q
      ring
    · exact Continuous.intervalIntegrable (by unfold phase phi; fun_prop) _ _
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  have h0 : f 0 = 1+q := by simp [f,phase,phi]
  have h1 : f 1 = phase t x := by simp [f]
  rw [h0,h1,sub_add_eq_sub_sub] at he
  rw [secondDiff,← integral_const_mul,← he]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by unfold q; ring

theorem diff_at_node (t : ℝ) :
    firstDiff t 0 = phi t ∧ secondDiff t 0 = (phi t)^2/2 := by
  have h (u : ℝ) : phase (t*u) 0 = 1 := by simp [phase]
  simp only [firstDiff,secondDiff,h,mul_one,smallMeasure,
    ← intervalIntegral.integral_of_le zero_le_one]
  constructor
  · simp [intervalIntegral.integral_const]
  have he : (∫ u in (0:ℝ)..1, 1-(u:ℂ)) = (1:ℂ)/2 := by
    let f := fun u : ℝ => (u:ℂ) - (u:ℂ)^2/2
    have hf : (∫ u in (0:ℝ)..1, 1-(u:ℂ)) = f 1 - f 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u _
        have hd := (hasDerivAt_id' u).ofReal_comp
        convert hd.sub ((hd.pow 2).div_const 2) using 1
        push_cast
        ring
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hf]
    norm_num [f]
  rw [intervalIntegral.integral_const_mul,he]
  ring

/-- Both rational columns at once. The two cancellations are precisely
the value and first derivative conditions on the finite spectrum. -/
theorem rational_columns {ι : Type} (S : Finset ι) (b : ι → ℂ) (t : ι → ℝ)
    (h₀ : ∑ j ∈ S, b j = 0) (h₁ : ∑ j ∈ S, b j * phi (t j) = 0) (x : ℝ) :
    (x:ℂ) * (∑ j ∈ S, b j * firstDiff (t j) x) =
      ∑ j ∈ S, b j * phase (t j) x ∧
    (x:ℂ)^2 * (∑ j ∈ S, b j * secondDiff (t j) x) =
      ∑ j ∈ S, b j * phase (t j) x := by
  constructor
  · rw [Finset.mul_sum]
    simp_rw [mul_left_comm (x:ℂ) (b _) _,first_identity,mul_sub,mul_one,Finset.sum_sub_distrib,
      h₀,sub_zero]
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm ((x:ℂ)^2) (b _) _,second_identity,mul_sub,mul_one,← mul_assoc (b _)
    (phi _) (x:ℂ),Finset.sum_sub_distrib,h₀,← Finset.sum_mul,h₁,zero_mul,sub_zero]

end PlanarLJ.Spectral
