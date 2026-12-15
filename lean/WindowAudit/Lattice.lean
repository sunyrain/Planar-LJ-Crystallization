import WindowAudit.Grid

/-! Summability, optimal dilation and the first absolute moment for the 12–6 law.
    The coordinate sum at the origin vanishes by Lean's convention 1/0 = 0.
    Atoms are distinct, so this only suppresses the diagonal. -/

noncomputable section
open Finset
namespace WindowAudit

def wt (u : Z) : ℝ := |(u.1:ℝ)| + |(u.2:ℝ)|
theorem wt_nonneg (u : Z) : 0 ≤ wt u := add_nonneg (abs_nonneg _) (abs_nonneg _)

def major (k : ℤ) : ℝ := 1 / (1 + (k:ℝ)^2)
theorem major_sum : Summable major := by
  have h0 : Summable (fun k : ℤ => if k = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  have h2 : Summable (fun k : ℤ => 1 / (k : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  refine Summable.of_nonneg_of_le (by intro k; unfold major; positivity) ?_ (h0.add h2)
  intro k
  by_cases h : k = 0
  · simp [h,major]
  · simp only [h, if_false, zero_add,major]
    have hn : (k:ℝ) ≠ 0 := by exact_mod_cast h
    exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hn) (by linarith)

def invQ (n : ℕ) (u : Z) : ℝ := 1 / Q u ^ n
theorem invQ_nonneg (n : ℕ) (u : Z) : 0 ≤ invQ n u := by
  have := Q_nonneg u
  unfold invQ
  positivity

private theorem wt_le (u : Z) : wt u ≤ 2 * Q u := by
  have t (z : ℤ) : |(z:ℝ)| ≤ (z:ℝ)^2 := by
    by_cases h : z = 0
    · simp [h]
    have h1 : (1:ℝ) ≤ |(z:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr h))
    nlinarith [sq_abs (z:ℝ)]
  exact (add_le_add (t _) (t _)).trans (Q_control _)

theorem weighted_invQ {n : ℕ} (hn : 3 ≤ n) :
    Summable (fun u : Z => (1 + wt u) * invQ n u) := by
  have hm : 0 ≤ major := fun k => by unfold major; positivity
  have hu := (major_sum.mul_of_nonneg major_sum hm hm).mul_left (27:ℝ)
  refine Summable.of_nonneg_of_le (fun u => mul_nonneg (by have := wt_nonneg u; positivity)
    (invQ_nonneg n u)) ?_ hu
  intro u
  by_cases h : u = 0
  · have hn0 : n ≠ 0 := by omega
    simp [h,invQ,hn0,major]
  have hq := Q_min u h
  have hq0 : 0 < Q u := by linarith
  have h1 : 1+(u.1:ℝ)^2 ≤ 3*Q u := by nlinarith [Q_control u,sq_nonneg (u.2:ℝ)]
  have h2 : 1+(u.2:ℝ)^2 ≤ 3*Q u := by nlinarith [Q_control u,sq_nonneg (u.1:ℝ)]
  have h3 : 1+wt u ≤ 3*Q u := by linarith [wt_le u]
  simp only [major,invQ]
  rw [div_mul_div_comm]
  simp only [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 3*Q u * ((3*Q u)*(3*Q u)) := by have := wt_nonneg u; gcongr
    _ = 27 * Q u^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hn) (by norm_num)

theorem sum_invQ {n : ℕ} (hn : 3 ≤ n) : Summable (invQ n) := by
  refine Summable.of_nonneg_of_le (invQ_nonneg n) ?_ (weighted_invQ hn)
  intro u
  exact le_mul_of_one_le_left (invQ_nonneg _ _) (by linarith [wt_nonneg u])

def Z6 := ∑' u, invQ 3 u
def Z12 := ∑' u, invQ 6 u
theorem Z6_pos : 0 < Z6 :=
  (sum_invQ (show 3 ≤ 3 by decide)).tsum_pos (invQ_nonneg _) (1,0) (by norm_num [invQ,Q])
theorem Z12_pos : 0 < Z12 :=
  (sum_invQ (show 3 ≤ 6 by decide)).tsum_pos (invQ_nonneg _) (1,0) (by norm_num [invQ,Q])

/-- α is the inverse sixth power of the physical lattice spacing, q is squared distance. -/
def potential (α q : ℝ) : ℝ := α^2 * (1 / q^6) - 2*α * (1 / q^3)
def bond (α : ℝ) (u : Z) := potential α (Q u)
def bulk (α : ℝ) := (∑' u, bond α u) / 2
def alphaStar := Z6 / Z12

theorem alphaStar_pos : 0 < alphaStar := div_pos Z6_pos Z12_pos
theorem bond_sum (α : ℝ) : Summable (bond α) :=
  ((sum_invQ (by decide : 3 ≤ 6)).mul_left (α^2)).sub
    ((sum_invQ (by decide : 3 ≤ 3)).mul_left (2*α))

theorem moment_sum (α : ℝ) : Summable (fun u => wt u * |bond α u|) := by
  have h := ((weighted_invQ (by decide : 3 ≤ 6)).mul_left (α^2)).sub
    ((weighted_invQ (by decide : 3 ≤ 3)).mul_left (2*α))
  have h' : Summable (fun u => (1 + wt u) * bond α u) := by
    apply h.congr
    intro u
    unfold bond potential invQ
    ring
  apply summable_abs_iff.mpr (show Summable (fun u => wt u * bond α u) by
      apply (h'.sub (bond_sum α)).congr
      intro u
      ring) |>.congr
  intro u
  rw [abs_mul, abs_of_nonneg (wt_nonneg u)]

theorem bulk_formula (α : ℝ) :
    bulk α = (α^2 * Z12 - 2*α*Z6)/2 := by
  have a := sum_invQ (by decide : 3 ≤ 6)
  have c := sum_invQ (by decide : 3 ≤ 3)
  change (∑' u, (α^2 * invQ 6 u - 2 * α * invQ 3 u)) / 2 = _
  rw [(a.mul_left (α^2)).tsum_sub (c.mul_left (2*α)), a.tsum_mul_left,c.tsum_mul_left]
  rfl

theorem optimal_dilation (α : ℝ) :
    bulk α = -(Z6^2)/(2*Z12) + Z12/2*(α-alphaStar)^2 := by
  rw [bulk_formula,alphaStar]
  have nz := Z12_pos.ne'
  field_simp
  ring

theorem bulk_min (α : ℝ) : bulk alphaStar ≤ bulk α := by
  rw [optimal_dilation,optimal_dilation α]
  nlinarith [mul_nonneg Z12_pos.le (sq_nonneg (α-alphaStar))]

end WindowAudit
