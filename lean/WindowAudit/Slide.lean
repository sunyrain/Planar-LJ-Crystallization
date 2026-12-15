import WindowAudit.Capped

/-! Closing the macroscopic gap strictly lowers the energy. -/
noncomputable section
open Finset Filter
namespace WindowAudit

def slid (m k : ℕ) := (block m).image lo ∪ (block m).image (hi k)

theorem new_dist {m k : ℕ} {u v : Z} (hu : u ∈ block m) (hv : v ∈ block m) (hk : k < m) :
    3*(k:ℝ)^2 ≤ d2 (lo u) (hi k v) ∧ d2 (lo u) (hi k v) < d2 (lo u) (hi m v) := by
  have hu' := (bounds (mem_product.mp hu).2).1
  have hv' := (bounds (mem_product.mp hv).2).1
  have hle : 2*b*k ≤ (hi k v).2 - (lo u).2 := by
    simp only [hi,lo]
    nlinarith [mul_nonneg bpos.le hu',mul_nonneg bpos.le hv']
  have hlt : (hi k v).2 - (lo u).2 < (hi m v).2 - (lo u).2 := by
    simp only [hi]
    have h' : (k:ℝ) < m := by exact_mod_cast hk
    nlinarith [bpos]
  have h0 : 0 ≤ 2*b*k := by have := bpos;positivity
  have hsq := pow_le_pow_left₀ h0 hle 2
  have hst := pow_lt_pow_left₀ hlt (h0.trans hle) (by decide : 2 ≠ 0)
  have eq : (2*b*k)^2 = 3*(k:ℝ)^2 := by rw [mul_pow,mul_pow,bsq];ring
  rw [eq] at hsq
  unfold d2
  rw [sub_sq_comm (lo u).2 (hi k v).2,sub_sq_comm (lo u).2 (hi m v).2]
  exact ⟨le_add_of_nonneg_of_le (sq_nonneg _) hsq,add_lt_add_left hst _⟩

theorem farther_costs_more {α q q' : ℝ} (ha : 0 < α)
    (hq : (α+1)^2 ≤ q) (hlt : q < q') : potential α q < potential α q' := by
  have h0 : 0 < q := by nlinarith
  have h1 := div_lt_div_of_pos_left ha (pow_pos h0 3)
    (pow_lt_pow_left₀ hlt h0.le (by decide : 3 ≠ 0))
  have h2 := ratio_small ha hq
  have h : psi α q < psi α q' := by
    unfold psi
    rw [sub_sq_comm,sub_sq_comm (α / q' ^3)]
    exact pow_lt_pow_left₀ (sub_lt_sub_left h1 _) (sub_nonneg.mpr h2) (by decide)
  rw [psi_energy,psi_energy] at h
  linarith

theorem slide_improves {m k : ℕ} {α : ℝ} (ha : 0 < α) (hk : k < m) (large : α+1 ≤ k) :
    (slid m k).card = (X m).card ∧ energy α (slid m k) < energy α (X m) := by
  have hm : 1 ≤ m := by omega
  have base : (α+1)^2 ≤ 3*(k:ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ α+1) large 2]
  have hd : Disjoint ((block m).image lo) ((block m).image (hi k)) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,he⟩ := mem_image.mp hq
    have h := base.trans (new_dist hu hv hk).1
    rw [he,d2_self] at h
    nlinarith
  constructor
  · rw [X_card hm,slid,card_union_of_disjoint hd,
      card_image_of_injective _ (inj_from_Q lo_d2),
      card_image_of_injective _ (inj_from_Q (hi_d2 k)),card_block,two_mul]
  · rw [slid,union_formula hd, X,union_formula (disjoint_images hm),
      inside m α (hi_d2 k),inside m α (hi_d2 m)]
    apply add_lt_add_left
    have hb : (block m).Nonempty := card_pos.mp (by rw [card_block];positivity)
    unfold cross
    apply sum_lt_sum_of_nonempty (hb.image lo)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [sum_image (inj_from_Q (hi_d2 k)).injOn,sum_image (inj_from_Q (hi_d2 m)).injOn]
    apply sum_lt_sum_of_nonempty hb
    intro v hv
    exact farther_costs_more ha (base.trans (new_dist hu hv hk).1) (new_dist hu hv hk).2

theorem counterexample_not_ground_states :
    ∀ᶠ m : ℕ in atTop, ∃ Y : Finset P, Y.card = (X m).card ∧
      energy alphaStar Y < energy alphaStar (X m) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (alphaStar+1)
  filter_upwards [eventually_gt_atTop k] with m hm
  exact ⟨slid m k,slide_improves alphaStar_pos hm hk.le⟩

end WindowAudit
