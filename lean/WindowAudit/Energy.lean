import WindowAudit.Boundary

/-! Total energy of the actual finite point set, including every cross pair. -/

noncomputable section
open Finset
namespace WindowAudit

def cross (α : ℝ) (A B : Finset P) := ∑ x ∈ A, ∑ y ∈ B, potential α (d2 x y)
def energy (α : ℝ) (S : Finset P) := cross α S S / 2
def excess (α : ℝ) (S : Finset P) := energy α S - S.card * bulk α
def crossC (α : ℝ) := α^2 + 2*|α|
theorem crossC_nonneg (α : ℝ) : 0 ≤ crossC α := by unfold crossC; positivity
theorem no_diag (α : ℝ) (x : P) : potential α (d2 x x) = 0 := by simp [potential]

theorem swap (α : ℝ) (A B : Finset P) : cross α A B = cross α B A := by
  unfold cross
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [d2_symm]

theorem cross_union {A B : Finset P} (h : Disjoint A B) (α : ℝ) (S : Finset P) :
    cross α (A ∪ B) S = cross α A S + cross α B S := sum_union h

theorem union_formula {A B : Finset P} (h : Disjoint A B) (α : ℝ) :
    energy α (A ∪ B) = (cross α A A + cross α B B)/2 + cross α A B := by
  rw [energy, cross_union h, swap α A (A ∪ B),swap α B (A ∪ B),
      cross_union h, cross_union h,swap α B A]
  ring

theorem inside (m : ℕ) (α : ℝ) {f : Z → P}
    (hf : ∀ u v, d2 (f u) (f v) = Q (v-u)) :
    cross α ((block m).image f) ((block m).image f) = patch α m := by
  have inj : Set.InjOn f ↑(block m) := (inj_from_Q hf).injOn
  unfold cross patch
  rw [sum_image inj]
  apply sum_congr rfl
  intro u _
  rw [sum_image inj]
  exact sum_congr rfl fun v _ => by rw [hf]; rfl

theorem cross_pair (α : ℝ) {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 3*(m:ℝ)^2 ≤ q) :
    |potential α q| ≤ crossC α / (m:ℝ)^4 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have h1 : 1 ≤ q := by nlinarith
  have h2 : (m:ℝ)^4 ≤ q^2 := by
    rw [show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have h3 : (m:ℝ)^4 ≤ q^3 := h2.trans (pow_le_pow_right₀ h1 (by decide))
  have h6 : (m:ℝ)^4 ≤ q^6 := h2.trans (pow_le_pow_right₀ h1 (by decide))
  have hq0 : 0 ≤ q := by linarith
  unfold potential crossC
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ 1 / q^6),abs_of_nonneg (by positivity : 0 ≤ 1 / q^3),
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_div,← mul_one_div (α^2) ((m:ℝ)^4),← mul_one_div (2*|α|)]
  exact add_le_add (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h6)
    (sq_nonneg _)) (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h3)
      (by positivity))

theorem cross_bound (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |cross α ((block m).image lo) ((block m).image (hi m))| ≤ crossC α := by
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold cross
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ (block m).image lo, ∑ _y ∈ (block m).image (hi m), crossC α / (m:ℝ)^4 := by
      refine sum_le_sum ?_
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum ?_
      intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact cross_pair α hm (cross_d2 hu hv)
    _ = crossC α := by
      simp only [sum_const,card_image_of_injective _ (inj_from_Q lo_d2),
        card_image_of_injective _ (inj_from_Q (hi_d2 m)),card_block,nsmul_eq_mul,Nat.cast_pow]
      field_simp

/-- The implicit surface-order constant is independent of the side length m. -/
theorem excess_bound (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |excess α (X m)| ≤ (cost α + crossC α) * m := by
  have h : energy α (X m) = patch α m +
      cross α ((block m).image lo) ((block m).image (hi m)) := by
    rw [X, union_formula (disjoint_images hm), inside m α lo_d2, inside m α (hi_d2 m)]
    ring
  rw [excess,h,X_card hm]
  push_cast
  rw [show ∀ x : ℝ, patch α m + x - 2 * (m:ℝ)^2 * bulk α =
        x - ((m:ℝ)^2*(2*bulk α) - patch α m) by intro x; ring]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply (abs_sub _ _).trans
  exact (add_le_add (cross_bound α hm) (patch_error α m)).trans
    (by nlinarith [crossC_nonneg α])

end WindowAudit
