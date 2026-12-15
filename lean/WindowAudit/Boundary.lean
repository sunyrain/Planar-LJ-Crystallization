import WindowAudit.Lattice

/-! The energy lost when each lattice patch is cut from an infinite lattice. -/
noncomputable section
open Finset
namespace WindowAudit

def cut (m : ℕ) (k : ℤ) := (axis m).filter (fun i => i+k ∉ axis m)

theorem cut_size (m : ℕ) (k : ℤ) : (cut m k).card ≤ k.natAbs := by
  by_cases hk : 0 ≤ k
  · have sub : cut m k ⊆ Ico ((m:ℤ)-k) (m:ℤ) := by
      intro i hi
      simp only [cut,axis,mem_filter,mem_Ico] at hi
      rw [mem_Ico];omega
    apply (card_le_card sub).trans
    rw [Int.card_Ico]
    omega
  · have sub : cut m k ⊆ Ico (0:ℤ) (-k) := by
      intro i hi
      simp only [cut,axis,mem_filter,mem_Ico] at hi
      rw [mem_Ico];omega
    apply (card_le_card sub).trans
    rw [Int.card_Ico]
    omega

def lost (m : ℕ) (d : Z) := (block m).filter (fun u => u + d ∉ block m)

theorem lost_size (m : ℕ) (d : Z) : ((lost m d).card : ℝ) ≤ m * wt d := by
  have sub : lost m d ⊆ (cut m d.1 ×ˢ axis m) ∪ (axis m ×ˢ cut m d.2) := by
    intro u hu
    simp only [lost,block,mem_filter,mem_product,Prod.fst_add,Prod.snd_add] at hu
    simp only [mem_union,mem_product,cut,mem_filter]
    tauto
  have card : (lost m d).card ≤ m * (d.1.natAbs + d.2.natAbs) := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_product,card_product,card_axis,Nat.mul_comm (cut m d.1).card, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left m (cut_size m _)) (Nat.mul_le_mul_left m (cut_size m _))
  have hr := Nat.cast_le (α := ℝ) |>.mpr card
  simpa [wt] using hr

def cost (α : ℝ) := ∑' d : Z, wt d * |bond α d|
theorem cost_nonneg (α : ℝ) : 0 ≤ cost α :=
  tsum_nonneg fun d => mul_nonneg (wt_nonneg d) (abs_nonneg _)

def tailFn (α : ℝ) (m : ℕ) (u d : Z) :=
  if u+d ∉ block m then bond α d else 0

theorem tail_summable (α : ℝ) (m : ℕ) (u : Z) : Summable (tailFn α m u) := by
  refine Summable.of_norm_bounded (bond_sum α).abs ?_
  intro d
  rw [Real.norm_eq_abs]
  unfold tailFn
  split
  · exact le_rfl
  · simp

theorem one_row (α : ℝ) (m : ℕ) (u : Z) :
    (∑' d, tailFn α m u d) = 2*bulk α - ∑ v ∈ block m, bond α (v-u) := by
  let present (d : Z) := if u+d ∈ block m then bond α d else 0
  have sum : (∑' d, present d) = ∑ v ∈ block m, bond α (v-u) := by
    rw [← (Equiv.subRight u).tsum_eq present]
    rw [tsum_eq_sum (s := block m) (by
      intro v hv
      simp [present,Equiv.subRight_apply,add_comm u,hv])]
    exact sum_congr rfl fun v hv => by simp [present,Equiv.subRight_apply,add_comm u,hv]
  have ps : Summable present := by
    refine Summable.of_norm_bounded (bond_sum α).abs ?_
    intro d
    rw [Real.norm_eq_abs]
    unfold present
    split <;> simp
  unfold bulk
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← sum, ← (bond_sum α).tsum_sub ps]
  apply tsum_congr
  intro d
  by_cases h : u+d ∈ block m <;> simp [tailFn,present,h]

def patch (α : ℝ) (m : ℕ) := ∑ u ∈ block m, ∑ v ∈ block m, bond α (v-u)

theorem patch_identity (α : ℝ) (m : ℕ) :
    (∑' d, ∑ u ∈ block m, tailFn α m u d) =
    (m:ℝ)^2 * (2 * bulk α) - patch α m := by
  rw [Summable.tsum_finsetSum (f := tailFn α m)
    (s := block m) (fun u _ => tail_summable α m u)]
  simp only [one_row,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul,card_block,Nat.cast_pow,patch]

theorem patch_error (α : ℝ) (m : ℕ) :
    |(m:ℝ)^2 * (2 * bulk α) - patch α m| ≤ m * cost α := by
  have hs : Summable (fun d => ∑ u ∈ block m, tailFn α m u d) :=
    summable_sum (f := tailFn α m) (fun u _ => tail_summable α m u)
  unfold cost
  rw [← patch_identity, ← Real.norm_eq_abs, ← (moment_sum α).tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs.norm).trans
    (hs.norm.tsum_le_tsum ?_ ((moment_sum α).mul_left (m:ℝ)))
  intro d
  rw [Real.norm_eq_abs]
  change |∑ u ∈ block m, if u+d ∉ block m then bond α d else 0| ≤ _
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul,abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lost_size m d) (abs_nonneg _)

end WindowAudit
