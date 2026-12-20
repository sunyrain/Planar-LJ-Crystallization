import InterpSites
import GaussFast
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def φ (j : ℤ) (s : ℝ) := Real.pi/36*(s-j)
def factorSq (j : ℤ) (s : ℝ) := (2*Real.sin (φ j s))^2
def logTerm (j : ℤ) (s : ℝ) := 2*(Real.pi/36)*Real.cos (φ j s)/Real.sin (φ j s)
def Q (n : ℤ) := fastC (n%36) n
def Δ (n : ℤ) := ∑ j ∈ residues.erase (n%36), logTerm j n

theorem phase_at (n : ℤ) (s : ℝ) :
    φ (n%36) s = Real.pi/36*(s-n) + (↑(n/36:ℤ):ℝ)*Real.pi := by
  have he : ((n%36:ℤ):ℝ) + 36*↑(n/36:ℤ) = n := by
    exact_mod_cast Int.emod_add_mul_ediv n 36
  unfold φ
  linarith only [congrArg (fun x => x * Real.pi) he]

theorem sin_self (n : ℤ) : Real.sin (φ (n%36) n) = 0 := by
  rw [phase_at,sub_self,mul_zero,zero_add,Real.sin_int_mul_pi]

theorem sin_other (n : ℤ) {j : ℤ} (hj : j ∈ residues.erase (n%36)) :
    Real.sin (φ j n) ≠ 0 := by
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
  obtain ⟨hl,hu⟩ := residue_range hmem
  intro hz
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hz
  have hid : (n:ℝ) = j + 36*(m:ℝ) := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    unfold φ at hm
    linarith only [hm]
  have h : n = j + 36*m := by exact_mod_cast hid
  exact hne (by rw [h,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu])

theorem q_pos (n : ℤ) : 0 < Q n := by
  unfold Q fastC cof
  apply mul_pos (by positivity)
  exact Finset.prod_pos fun j hj => sq_pos_of_ne_zero
    (mul_ne_zero (by norm_num) (sin_other n hj))

theorem factor_diff (j : ℤ) (x : ℝ) (h : Real.sin (φ j x) ≠ 0) :
    HasDerivAt (factorSq j) (factorSq j x * logTerm j x) x := by
  have hp : HasDerivAt (φ j) (Real.pi/36) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const (j:ℝ)).const_mul (Real.pi/36))
  apply ((hp.sin.const_mul 2).pow 2).congr_deriv
  simp only [factorSq,logTerm]
  push_cast
  field_simp

private theorem product_diff (S : Finset ℤ) (s : ℝ)
    (h : ∀ j ∈ S, Real.sin (φ j s) ≠ 0) :
    HasDerivAt (fun t => ∏ j ∈ S, factorSq j t)
      ((∏ j ∈ S, factorSq j s) * ∑ j ∈ S, logTerm j s) s := by
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1:ℝ)
  | @insert j S hj ih =>
    simp_rw [Finset.prod_insert hj,Finset.sum_insert hj]
    apply ((factor_diff j s (h j (Finset.mem_insert_self j S))).fun_mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr_deriv
    ring

theorem fastC_diff (n : ℤ) :
    HasDerivAt (fastC (n%36)) (Q n * Δ n) (n:ℝ) := by
  have hd := product_diff (residues.erase (n%36)) n (fun _ h => sin_other n h)
  apply (hd.const_mul (4*(Real.pi/36)^2)).congr_deriv
  unfold Q fastC cof Δ factorSq φ
  ring

theorem fastL_zero (n : ℤ) : fastL (n%36) n = 0 := by
  have hh := sin_self n
  unfold φ at hh
  rw [fastL,Real.sin_two_mul,hh]
  ring

theorem fastL_diff (n : ℤ) :
    HasDerivAt (fastL (n%36)) (Q n) (n:ℝ) := by
  let a := n%36
  let c := 2*(Real.pi/36)
  have hc := product_diff (residues.erase a) n (fun _ h => sin_other n h)
  have ht : HasDerivAt (fun s => 2*φ a s) c (n:ℝ) := by
    simpa only [mul_one] using ((((hasDerivAt_id' (n:ℝ)).sub_const (a:ℝ)).const_mul
      (Real.pi/36)).const_mul 2)
  have hh : 2*φ a n = ↑(n/36:ℤ)*(2*Real.pi) := by rw [phase_at]; ring
  apply ((ht.sin.const_mul c).fun_mul hc).congr_deriv
  simp only [hh,Real.cos_int_mul_two_pi,
    show Real.sin (↑(n/36:ℤ)*(2*Real.pi)) = 0 by
      simpa using Real.sin_add_int_mul_two_pi 0 (n/36)]
  unfold Q fastC cof c factorSq φ a
  ring

end Interpolation

end PlanarLJ.Spectral
