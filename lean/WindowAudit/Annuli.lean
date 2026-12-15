import WindowAudit.Basic

/-! Dyadic tail estimates for Corollary F.4a. The analytic hypotheses
    are the per-annulus bound and the packing count at each scale. -/
noncomputable section
open Finset
namespace WindowAudit

theorem annulus_cancel {α : Type} [AddCommGroup α] (S : Finset α)
    (symm : ∀ x ∈ S, -x ∈ S) (F : α → ℂ) (odd : ∀ x, F (-x) = -F x) :
    ∑ x ∈ S, F x = 0 := by
  have h : ∑ x ∈ S, F x = ∑ x ∈ S, F (-x) := by
    exact (sum_bij' (fun x _ => -x) (fun x _ => -x) symm symm
      (fun x _ => neg_neg x) (fun x _ => neg_neg x)
      (fun x _ => by rw [neg_neg]))
  simp only [odd,sum_neg_distrib] at h
  apply Complex.ext
  · have hr := congrArg Complex.re h
    simp only [Complex.neg_re] at hr
    rw [Complex.zero_re];linarith
  · have hi := congrArg Complex.im h
    simp only [Complex.neg_im] at hi
    rw [Complex.zero_im];linarith

theorem annulus_cutoff (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, (a (j+1)-a j) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ,h]
    ring

def tailWeight (D : ℕ → ℝ) (j : ℕ) := (1/32:ℝ)^j * D j

private theorem geom_8 : HasSum (fun j : ℕ => (1/8:ℝ)^j) (8/7) := by
  convert hasSum_geometric_of_lt_one (r:=(1/8:ℝ)) (by norm_num) (by norm_num) using 1
  norm_num

private theorem geom_32 : HasSum (fun j : ℕ => (1/32:ℝ)^j) (32/31) := by
  convert hasSum_geometric_of_lt_one (r:=(1/32:ℝ)) (by norm_num) (by norm_num) using 1
  norm_num

theorem annulus_budget {D : ℕ → ℝ} {B : ℝ} (hd : ∀ j, 0 ≤ D j)
    (hb : ∀ j, D j ≤ 4^j*B) : Summable (tailWeight D) ∧ ∑' j, tailWeight D j ≤ 8/7*B := by
  have h (j : ℕ) : tailWeight D j ≤ (1/8)^j*B := by
    unfold tailWeight
    apply (mul_le_mul_of_nonneg_left (hb j) (by positivity : 0 ≤ (1/32:ℝ)^j)).trans_eq
    rw [← mul_assoc,← mul_pow]
    norm_num
  have h' (j : ℕ) : 0 ≤ tailWeight D j := mul_nonneg (by positivity) (hd j)
  have h₁ := Summable.of_nonneg_of_le h' h (geom_8.mul_right B).summable
  exact ⟨h₁,hasSum_le h h₁.hasSum (geom_8.mul_right B)⟩

theorem annulus_packing {α : Type} (S : Finset α) (D : α → ℕ → ℝ) {B : ℝ}
    (hd : ∀ x ∈ S, ∀ j, 0 ≤ D x j) (hb : ∀ j, ∑ x ∈ S, D x j ≤ 4^j*B) :
    ∑ x ∈ S, (∑' j, tailWeight (D x) j) ≤ 8/7*B := by
  have h (x : α) (hx : x ∈ S) : Summable (tailWeight (D x)) := by
    refine (annulus_budget (B:=B) (hd x hx) ?_).1
    exact fun j => (single_le_sum (f:=fun i => D i j) (fun i hi => hd i hi j) hx).trans (hb j)
  rw [← Summable.tsum_finsetSum (f:=fun x => tailWeight (D x)) h]
  have p := annulus_budget (D:=fun j => ∑ x ∈ S, D x j)
    (fun j => sum_nonneg (fun i hi => hd i hi j)) hb
  simpa only [tailWeight,mul_sum] using p.2

theorem annulus_cauchy {D : ℕ → ℝ} (hd : ∀ j, 0 ≤ D j) (hs : Summable (tailWeight D)) :
    Summable (fun j => (1/32:ℝ)^j*Real.sqrt (D j)) ∧
    (∑' j, (1/32:ℝ)^j*Real.sqrt (D j))^2 ≤ 32/31 * ∑' j, tailWeight D j := by
  let w : ℕ → ℝ := fun j => (1/32:ℝ)^j
  let a : ℕ → ℝ := fun j => w j * Real.sqrt (D j)
  have hw (j : ℕ) : 0 ≤ w j := by unfold w;positivity
  have hp (j : ℕ) : 0 ≤ tailWeight D j := mul_nonneg (hw j) (hd j)
  have ha (j : ℕ) : 0 ≤ a j := mul_nonneg (hw j) (Real.sqrt_nonneg _)
  have hg : HasSum w (32/31) := geom_32
  let K := (32/31:ℝ) * ∑' j, tailWeight D j
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (tsum_nonneg hp)
  have h (s : Finset ℕ) : ∑ j ∈ s, a j ≤ Real.sqrt K := by
    rw [Real.le_sqrt (sum_nonneg fun i _ => ha i) hK]
    have h₁ := sum_sq_le_sum_mul_sum_of_sq_eq_mul s (r:=a)
      (fun i _ => hw i) (fun i _ => hp i) (fun i _ => by
        simp only [a,w,tailWeight,mul_pow,Real.sq_sqrt (hd i)]
        ring)
    refine h₁.trans (mul_le_mul ?_ (hs.sum_le_tsum s (fun i _ => hp i))
      (sum_nonneg fun i _ => hp i) (by norm_num))
    exact (hg.summable.sum_le_tsum s (fun i _ => hw i)).trans_eq hg.tsum_eq
  have h₀ := summable_of_sum_range_le ha (fun n => h (range n))
  exact ⟨h₀, (Real.le_sqrt (tsum_nonneg ha) hK).mp (h₀.tsum_le_of_sum_le h)⟩

end WindowAudit
