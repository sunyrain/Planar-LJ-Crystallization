import CapWindowTurn
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {X : Config ℝ} {B : Bulk ℝ} {a b c e : Pt} {δ ρ : ℝ}

theorem factor (hb : B.correct) (z : ℂ) :
    ∏ i ∈ Finset.range 6, (z - root6 B ^ i) = z^6-1 := by
  let w := root6 B
  have h₂ : w^2 = w-1 := root6_quad hb
  have h₃ : w^3 = -1 := root6_cube hb
  have h₄ : w^4 = -w := by rw [pow_succ,h₃,neg_one_mul]
  have h₅ : w^5 = -(w-1) := by rw [pow_succ,h₄,neg_mul,← sq,h₂]
  have he : (z-1)*(z-(w-1))*(z- -w) = z^3-1 := by
    linear_combination -(z-1)*h₂
  have ho : (z-w)*(z- -1)*(z- -(w-1)) = z^3+1 := by
    linear_combination -(z+1)*h₂
  rw [show z^6-1 = (z^3-1)*(z^3+1) by ring,← he,← ho]
  change ∏ i ∈ Finset.range 6, (z - w^i) = _
  norm_num [Finset.prod_range_succ,h₂,h₃,h₄,h₅]
  ring

/-- Branch-free control of a sixth root. The exponent is immaterial
for a fixed window and no continuous choice of root is needed. -/
theorem near_root (hb : B.correct) (hd : 0 ≤ δ) {z : ℂ} (hz : ‖z^6-1‖ < δ^6) :
    ∃ k : ℕ, k < 6 ∧ ‖z-root6 B^k‖ < δ := by
  by_contra! h
  rw [← factor hb,norm_prod] at hz
  have hh := Finset.prod_le_prod (s := Finset.range 6)
    (f := fun _ => δ) (g := fun k => ‖z-root6 B^k‖)
    (fun _ _ => hd) (fun k hk => h k (Finset.mem_range.mp hk))
  exact hz.not_ge (by simpa using hh)

theorem unit_sixth (he : unit e) :
    Push.asComplex (sixth e) = (Push.asComplex e)^6 := by
  have h := phase_vec origin e
  rw [Flux.phase,Push.vec,show Push.asComplex origin = 0 from rfl,sub_zero,
    asComplex_norm he,one_pow,Complex.ofReal_one,div_one] at h
  simpa [csub,origin] using h.symm

private theorem dir_phase (he : unit e) (a b : Pt) :
    ‖(dir e a b / (len a b:ℂ))^6 - 1‖ =
      ‖Push.asComplex (sixth (csub b a)) - Push.asComplex (sixth e)‖ := by
  have hs := asComplex_norm (unitSixth (v := e) (by rw [show norm2 e = 1 from he]; norm_num))
  have h₁ : conj (Push.asComplex (sixth e)) * Push.asComplex (sixth e) = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hs,one_pow,Complex.ofReal_one]
  have h₂ : (dir e a b / (len a b:ℂ))^6 =
      conj (Push.asComplex (sixth e)) * Push.asComplex (sixth (csub b a)) := by
    rw [unit_sixth he,← phase_vec,Flux.phase,dir_eq,div_pow,mul_pow,map_pow,
      len_complex,Complex.ofReal_pow,mul_div_assoc]
    rfl
  rw [h₂,← h₁,← mul_sub,norm_mul,Complex.norm_conj,hs,one_mul]

theorem len_small {x y : Pt} (hd : 0 < δ) (h : dist x y < δ/2) : len x y < δ := by
  nlinarith only [hd,(d2_sup x y).2,len_sq x y,
    pow_le_pow_left₀ dist_nonneg h.le 2]

private theorem dir_unit (he : unit e) (h : bond a b) (hd : 0 ≤ δ)
    (hc : penal Real.sqrt (d2 a b) ≤ δ^2) :
    ‖dir e a b - dir e a b/(len a b:ℂ)‖ ≤ 3*δ := by
  have hp : 0 < len a b := Real.sqrt_pos.mpr (by linarith only [h.1])
  have hn : (len a b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show dir e a b - dir e a b/(len a b:ℂ) =
      dir e a b/(len a b:ℂ) * ((len a b:ℂ)-1) by field_simp]
  rw [norm_mul,norm_div,dir_norm he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    div_self hp.ne',one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  have hv := dev_cost h
  rw [← len_sq] at hv hc
  have h₁ : |len a b^2-1| ≤ 3*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]; linarith only [hv,hc,sq_nonneg δ]
  rw [show len a b^2-1 = (len a b-1)*(len a b+1) by ring,abs_mul] at h₁
  exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hp,le_abs_self (len a b+1)])).trans h₁

def Ready (X : Config ℝ) (B : Bulk ℝ) (e a : Pt) (ρ : ℝ) :=
  ∃ k : ℕ, k ≤ 7 ∧ ∃ b ∈ X, bond a b ∧ ‖dir e a b - root6 B^k‖ ≤ ρ

theorem start_ready (hb : B.correct) (he : unit e) (hs : Star X δ a) (hd : 0 < δ)
    (h : bond a b) (hm : b ∈ X)
    (hz : dist (sixth (csub b a)) (sixth e) < δ^6/2) : Ready X B e a (4*δ) := by
  obtain ⟨c,_,hc⟩ := hs.extend b hm h
  have hi : penal Real.sqrt (d2 a b) ≤ δ^2 := by
    have h₁ : 0 ≤ penal Real.sqrt (d2 b c) := by unfold penal; positivity
    have h₂ : 0 ≤ penal Real.sqrt (d2 c a) := by unfold penal; positivity
    unfold strain at hc
    linarith only [hc,h₁,h₂]
  have hv := len_small (by positivity : 0 < δ^6) hz
  rw [← dist_complex,dist_eq_norm,← dir_phase he] at hv
  obtain ⟨k,hk,he'⟩ := near_root hb hd.le hv
  refine ⟨k,by omega,b,hm,h,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (dir_unit he h hd.le hi) he'.le).trans_eq (by ring))

end PlanarLJ.Cap.Window
