import WindowAudit.Compression
import WindowAudit.Energy

/-! A continuous capped energy on configurations allowing repeated labels.
    Unit shift per ordered pair keeps all summands nonnegative. -/
noncomputable section
open Finset
namespace WindowAudit
variable {n : ℕ} {α : ℝ}

def psi (α q : ℝ) := (α / q^3 - 1)^2
def cutSq (n : ℕ) (α : ℝ) := min 1 (α / ((n:ℝ)+2))
theorem cutSq_pos (n : ℕ) (ha : 0 < α) : 0 < cutSq n α :=
  lt_min zero_lt_one (by positivity)

theorem psi_energy (α q : ℝ) : psi α q = potential α q + 1 := by
  unfold psi potential
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem cap_high (n : ℕ) (ha : 0 < α) : (n:ℝ)^2 < psi α (cutSq n α) := by
  have ht := cutSq_pos n ha
  have hl : cutSq n α ≤ 1 := min_le_left _ _
  have hq : cutSq n α ^ 3 ≤ cutSq n α := by
    nlinarith [mul_le_mul_of_nonneg_left (show cutSq n α ^ 2 ≤ 1 by nlinarith) ht.le]
  have h : (n:ℝ)+2 ≤ α / cutSq n α ^ 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n+2)).mp
    exact hq.trans (min_le_right _ _)
  unfold psi
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

theorem ratio_small (ha : 0 < α) {q : ℝ} (hq : (α+1)^2 ≤ q) :
    α/q^3 ≤ 1 := by
  have h1 : 1 ≤ q := by nlinarith
  have hp : 0 < q := by linarith
  have hm := pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
  rw [pow_one] at hm
  exact (div_le_one (by positivity)).mpr (by nlinarith)

theorem compress_pair (ha : 0 < α) (x : Config n) (i j : Fin n) :
    psi α (d2 (compress x (α+1) i) (compress x (α+1) j)) ≤ psi α (d2 (x i) (x j)) := by
  obtain ⟨h,h'⟩ := compress_dist x (by linarith : 0 ≤ α+1) i j
  rcases h' with he|he
  · rw [he]
  · have hp := ratio_small ha he
    have h1 : 0 < d2 (compress x (α+1) i) (compress x (α+1) j) := by nlinarith
    have hc := div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ h1.le h 3)
    unfold psi
    nlinarith

theorem clamped_le (ha : 0 < α) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    psi α (max (cutSq n α) q) ≤ psi α q := by
  rcases le_total (cutSq n α) q with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  have ht := cutSq_pos n ha
  have hl : cutSq n α ≤ 1 := min_le_left _ _
  have hu : cutSq n α ≤ α := (min_le_right _ _).trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [show 0 ≤ (n:ℝ) by positivity])
  have hq' : cutSq n α ^ 3 ≤ cutSq n α := by
    nlinarith [mul_le_mul_of_nonneg_left (show cutSq n α ^ 2 ≤ 1 by nlinarith) ht.le]
  have hp := (one_le_div (by positivity : 0 < cutSq n α ^ 3)).mpr (hq'.trans hu)
  have hc := div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ hq.le h 3)
  unfold psi
  nlinarith

def entry (α : ℝ) (x : Config n) (i j : Fin n) :=
  if i = j then (1:ℝ) else psi α (max (cutSq n α) (d2 (x i) (x j)))
def capped (α : ℝ) (x : Config n) := ∑ i, ∑ j, entry α x i j
theorem entry_nonneg (α : ℝ) (x : Config n) (i j : Fin n) : 0 ≤ entry α x i j := by
  unfold entry psi
  split <;> positivity

theorem continuous_capped (n : ℕ) (ha : 0 < α) :
    Continuous (fun x : Config n => capped α x) := by
  unfold capped
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  by_cases h : i = j
  · simp only [entry,h,if_true]
    exact continuous_const
  simp only [entry,h,if_false,psi]
  have ht : Continuous (fun x : Config n => max (cutSq n α) (d2 (x i) (x j))) := by
    unfold d2
    fun_prop
  have ht3 := ht.pow 3
  have hc : Continuous (fun x : Config n => α / (max (cutSq n α) (d2 (x i) (x j)))^3) :=
    continuous_const.div ht3 fun x =>
      (pow_pos (lt_of_lt_of_le (cutSq_pos n ha) (le_max_left _ _)) 3).ne'
  exact (hc.sub continuous_const).pow 2

theorem cap_separation {x : Config n} (ha : 0 < α) (ht : capped α x ≤ (n:ℝ)^2)
    (i j : Fin n) (h : i ≠ j) : cutSq n α < d2 (x i) (x j) := by
  by_contra! he
  have hub : entry α x i j ≤ capped α x := by
    refine le_trans (single_le_sum (f := fun k => entry α x i k)
      (fun _ _ => entry_nonneg _ _ _ _) (mem_univ j)) ?_
    exact single_le_sum (f := fun k => ∑ l, entry α x k l)
      (fun _ _ => sum_nonneg fun _ _ => entry_nonneg _ _ _ _) (mem_univ i)
  rw [entry,if_neg h,max_eq_left he] at hub
  exact (cap_high n ha).not_ge (hub.trans ht)

end WindowAudit
