import WindowAudit.Capped

/-! Existence of minimizers for each particle number, without assuming a
    crystallization theorem, a minimum separation theorem, or a container. -/
noncomputable section
open Finset
namespace WindowAudit
variable {n : ℕ} {α : ℝ}
def sites (x : Config n) : Finset P := univ.image x

theorem list_sites {S : Finset P} (hc : S.card = n) :
    ∃ x : Config n, Function.Injective x ∧ sites x = S := by
  let e := (Finset.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  ext p
  simp only [sites,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩; exact (e i).property
  · intro h
    obtain ⟨i,hi⟩ := e.surjective ⟨p,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem actual_sum (α : ℝ) {x : Config n} (hx : Function.Injective x) :
    (∑ i, ∑ j, psi α (d2 (x i) (x j))) = 2*energy α (sites x) + (n:ℝ)^2 := by
  have hc : cross α (sites x) (sites x) = ∑ i, ∑ j, potential α (d2 (x i) (x j)) := by
    unfold cross sites
    rw [sum_image hx.injOn]
    exact sum_congr rfl (fun _ _ => sum_image hx.injOn)
  rw [energy,hc]
  simp only [psi_energy,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem d2_pos {x : Config n} (hx : Function.Injective x) (i j : Fin n) (h : i ≠ j) :
    0 < d2 (x i) (x j) := by
  by_contra! hq
  apply h
  apply hx
  unfold d2 at hq
  apply Prod.ext
  · nlinarith [sq_nonneg ((x i).2 - (x j).2)]
  · nlinarith [sq_nonneg ((x i).1 - (x j).1)]

theorem compressed_cap (ha : 0 < α) {x : Config n} (hx : Function.Injective x) :
    capped α (compress x (α+1)) ≤ ∑ i, ∑ j, psi α (d2 (x i) (x j)) := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : i = j
  · simp [entry,h,psi]
  obtain ⟨_,h'⟩ := compress_dist x (by linarith : 0 ≤ α+1) i j
  have hp : 0 < d2 (compress x (α+1) i) (compress x (α+1) j) := by
    rcases h' with e|e
    · rw [e];exact d2_pos hx i j h
    · nlinarith
  rw [entry,if_neg h]
  exact (clamped_le ha n hp).trans (compress_pair ha x i j)

def testLine (n : ℕ) (R : ℝ) : Config n := fun i => ((i.val:ℝ)*R,0)

theorem line_small (n : ℕ) (ha : 0 < α) :
    ∃ x ∈ cube n (α+1), capped α x ≤ (n:ℝ)^2 := by
  have hr : 0 < α+1 := by linarith
  refine ⟨testLine n (α+1), ?_, ?_⟩
  · exact ⟨fun i => ⟨mul_nonneg (by positivity) hr.le,le_rfl⟩,
      fun i => ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hr.le,
        mul_nonneg (by positivity) hr.le⟩⟩
  · calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) := by
        refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
        by_cases h : i = j
        · simp [entry,h]
        have hsq : (1:ℝ) ≤ ((i.val:ℝ) - (j.val:ℝ))^2 := by
          have hn : i.val ≠ j.val := fun e => h (Fin.ext e)
          rcases lt_or_gt_of_ne hn with l|l
          · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast l
            nlinarith
          · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast l
            nlinarith
        have hle : (α+1)^2 ≤ d2 (testLine n (α+1) i) (testLine n (α+1) j) := by
          simp only [testLine,d2,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,
            ← sub_mul,mul_pow]
          exact le_mul_of_one_le_left (sq_nonneg _) hsq
        have hu := ratio_small ha (hle.trans (le_max_right (cutSq n α) _))
        rw [entry,if_neg h,psi]
        have hp : 0 ≤ α / max (cutSq n α)
            (d2 (testLine n (α+1) i) (testLine n (α+1) j)) ^ 3 :=
          div_nonneg ha.le (pow_nonneg ((cutSq_pos n ha).le.trans (le_max_left _ _)) _)
        nlinarith
      _ = _ := by simp [sq]

theorem free_minimum (n : ℕ) (ha : 0 < α) :
    ∃ S : Finset P, S.card = n ∧ ∀ T : Finset P, T.card = n → energy α S ≤ energy α T := by
  obtain ⟨z,hz,hz'⟩ := line_small n ha
  have hk : IsCompact (cube n (α+1)) := isCompact_Icc
  obtain ⟨x,_,hx⟩ := hk.exists_isMinOn ⟨z,hz⟩ (continuous_capped n ha).continuousOn
  have hlow : capped α x ≤ (n:ℝ)^2 := (hx hz).trans hz'
  have hsep := cap_separation ha hlow
  have hi : Function.Injective x := by
    intro i j he
    by_contra hn
    have h := (cutSq_pos n ha).trans (hsep i j hn)
    simp [he] at h
  have equal : capped α x = 2 * energy α (sites x) + (n:ℝ)^2 := by
    rw [← actual_sum α hi]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [entry,h,psi]
    · rw [entry,if_neg h,max_eq_right (hsep i j h).le]
  refine ⟨sites x,by rw [sites,card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_⟩
  intro T hT
  obtain ⟨y,hy,rfl⟩ := list_sites hT
  have h := (hx (compress_mem y (by linarith : 0 ≤ α+1))).trans (compressed_cap ha hy)
  simp only [actual_sum α hy,equal] at h
  linarith

theorem LJ_minimum (n : ℕ) :
    ∃ S : Finset P, S.card = n ∧ ∀ T : Finset P, T.card = n →
      energy alphaStar S ≤ energy alphaStar T := free_minimum n alphaStar_pos

end WindowAudit
