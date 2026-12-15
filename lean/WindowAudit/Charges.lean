import WindowAudit.Defects

/-! The finite part of Lemma 2. Geometry supplies the diameter-disc point and
    the at-most-four preimages of the charge assignment. The inequalities on
    g are the separate analytic statement (3). -/

noncomputable section
open Finset Classical
namespace WindowAudit

theorem short_nonedges {a c r : ℝ} (ha : 855/1000 ≤ a) (hc : a ≤ c)
    (hr : 0 ≤ r) (hd : a^2+c^2 ≤ r^2) (hl : r ≤ 131/100) :
    12091/10000 ≤ r ∧ a < 93/100 ∧ c < 1 ∧ a ≤ r / Real.sqrt 2 ∧ r / Real.sqrt 2 < 1 := by
  have ha' : 0 ≤ a := by linarith
  have hc' := ha'.trans hc
  have h : a^2 ≤ c^2 := pow_le_pow_left₀ ha' hc 2
  have r2 : r^2 ≤ (131/100:ℝ)^2 := pow_le_pow_left₀ hr hl 2
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ hr
    rw [mul_pow,h2]
    linarith
  · rw [div_lt_iff₀ (by positivity), one_mul]
    nlinarith [Real.sqrt_nonneg 2]

theorem defect_decreasing {a r : ℝ} (ha : 0 < a) (hl : a ≤ r) (hr : r ≤ 1) :
    defectRatio r ≤ defectRatio a := by
  have hp := ha.trans_le hl
  rw [defectRatio,defectRatio,div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ ha.le hl 8)
    (by positivity) (sq_nonneg _)

def reserve (a : ℝ) := if a < 93/100 then defectRatio a else 0

theorem reserve_nonneg (a : ℝ) : 0 ≤ reserve a := by
  unfold reserve defectRatio
  split <;> positivity

theorem nonedge_debit {a c r g : ℝ}
    (ha : 855/1000 ≤ a) (hc : a ≤ c) (hr : 0 ≤ r)
    (hd : a^2+c^2 ≤ r^2) (hl : r < 131/100)
    (kernel : 12091/10000 ≤ r → -defectRatio (r/Real.sqrt 2) ≤ g) :
    -reserve a ≤ g := by
  obtain ⟨h0,h1,_,h2,h3⟩ := short_nonedges ha hc hr hd hl.le
  rw [reserve,if_pos h1]
  exact (neg_le_neg (defect_decreasing (by linarith) h2 h3.le)).trans (kernel h0)

theorem edge_reserve {a g : ℝ}
    (close : a < 131/100 → 36*defectRatio a ≤ firstShift + g)
    (far : 131/100 ≤ a → 0 ≤ g) :
    bondWeight a + 4 * reserve a ≤ firstShift + g := by
  unfold bondWeight reserve
  by_cases h : a < 93/100
  · rw [if_pos h, if_pos h]
    linarith [close (by linarith)]
  rw [if_neg h,if_neg h]
  split
  · next h' => linarith [close h']
  · next h' => linarith [far (le_of_not_gt h')]

/-- Negative nonedge losses can use the reserve of their assigned edge. -/
theorem debit_sum {β : Type*} (E : Finset Edge) (N : Finset β)
    (charge : β → Edge) (g : β → ℝ)
    (assigned : ∀ y ∈ N, charge y ∈ E)
    (capacity : ∀ e ∈ E, (N.filter fun y => charge y = e).card ≤ 4)
    (debit : ∀ y ∈ N, -reserve (lengthE (charge y)) ≤ g y) :
    -(∑ e ∈ E, 4 * reserve (lengthE e)) ≤ ∑ y ∈ N, g y := by
  have h₁ : ∑ y ∈ N, reserve (lengthE (charge y)) ≤
      ∑ e ∈ E, 4 * reserve (lengthE e) := by
    rw [← sum_fiberwise_of_maps_to assigned (fun y => reserve (lengthE (charge y)))]
    refine sum_le_sum fun e he => ?_
    let C := N.filter fun y => charge y = e
    calc
      _ = ∑ _y ∈ C, reserve (lengthE e) :=
        sum_congr rfl (fun y hy => by rw [(mem_filter.mp hy).2])
      _ = (C.card:ℝ) * reserve (lengthE e) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast capacity e he)
        (reserve_nonneg _)
  have h₂ := sum_le_sum (s:=N) debit
  rw [sum_neg_distrib] at h₂
  exact (neg_le_neg h₁).trans h₂

/-- Exact pair bookkeeping, from the identity preceding (4) to its conclusion.
    N collects short nonedges and other is the remaining nonnegative sum. -/
theorem charged_energy {β : Type*} {E : Finset Edge} {N : Finset β}
    {charge : β → Edge} {g : β → ℝ} {edgeG : Edge → ℝ}
    {Δ K other : ℝ} {h : ℕ}
    (identity : Δ = K + firstShift * (h+3) + (∑ e ∈ E, (firstShift+edgeG e)) +
      (∑ y ∈ N, g y) + other)
    (ho : 0 ≤ other)
    (close : ∀ e ∈ E, lengthE e < 131/100 →
      36*defectRatio (lengthE e) ≤ firstShift + edgeG e)
    (far : ∀ e ∈ E, 131/100 ≤ lengthE e → 0 ≤ edgeG e)
    (assigned : ∀ y ∈ N, charge y ∈ E)
    (capacity : ∀ e ∈ E, (N.filter fun y => charge y = e).card ≤ 4)
    (debit : ∀ y ∈ N, -reserve (lengthE (charge y)) ≤ g y) :
    K + firstShift * (h+3) + bondSum E ≤ Δ := by
  have he := sum_le_sum (s:=E) (fun e he => edge_reserve (close e he) (far e he))
  rw [sum_add_distrib] at he
  unfold bondSum
  linarith only [he,debit_sum E N charge g assigned capacity debit,identity,ho]

end WindowAudit
