import WindowAudit.Minima

/-! A surface-order upper bound for every N, including non-square counts. -/
noncomputable section
open Finset
namespace WindowAudit
def mass (α : ℝ) := ∑' u, |bond α u|
theorem mass_nonneg (α : ℝ) : 0 ≤ mass α := tsum_nonneg (fun _ => abs_nonneg _)

def tile (m : ℕ) := (block m).image lo
theorem tile_card (m : ℕ) : (tile m).card = m^2 := by
  rw [tile,card_image_of_injective _ (inj_from_Q lo_d2),card_block]

theorem interaction_le (α : ℝ) {m : ℕ} {S T : Finset P}
    (hs : S ⊆ tile m) (ht : T ⊆ tile m) :
    |cross α S T| ≤ S.card * mass α := by
  unfold cross
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show (S.card:ℝ)*mass α = ∑ _p ∈ S, mass α by simp]
  apply sum_le_sum
  intro p hp
  obtain ⟨u,_,rfl⟩ := mem_image.mp (hs hp)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _)).trans
  rw [tile,sum_image (inj_from_Q lo_d2).injOn]
  simp only [lo_d2]
  have eq : ∑ v ∈ block m, |potential α (Q (v-u))| =
      ∑ d ∈ (block m).image (Equiv.subRight u), |bond α d| := by
    rw [sum_image (Equiv.subRight u).injective.injOn];rfl
  rw [eq]
  exact (bond_sum α).abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem remove_le (α : ℝ) {m : ℕ} {S : Finset P} (hs : S ⊆ tile m) :
    energy α S ≤ patch α m / 2 + ((tile m \ S).card : ℝ) * mass α := by
  let T := tile m \ S
  have ht : T ⊆ tile m := sdiff_subset
  have hdis : Disjoint S T := disjoint_sdiff
  have hu : S ∪ T = tile m := union_sdiff_of_subset hs
  have e : patch α m = cross α S S + cross α T S + cross α T (tile m) := by
    rw [← inside m α lo_d2]
    change cross α (tile m) (tile m) = _
    calc
      _ = cross α S (tile m) + cross α T (tile m) := by
        rw [← cross_union hdis,hu]
      _ = _ := by rw [swap α S (tile m),← cross_union hdis,hu]
  have h1 := (abs_le.mp (interaction_le α ht hs)).1
  have h2 := (abs_le.mp (interaction_le α ht (Subset.refl _))).1
  change cross α S S / 2 ≤ patch α m / 2 + (T.card:ℝ) * mass α
  linarith

def surfaceC (α : ℝ) := cost α + 3 * (mass α + |bulk α|)

theorem trial (n : ℕ) (α : ℝ) :
    ∃ S : Finset P, S.card = n ∧ energy α S ≤ n*bulk α + surfaceC α * Real.sqrt n := by
  by_cases hn : n = 0
  · exact ⟨∅,by simp [hn],by simp [hn,energy,cross]⟩
  let m := n.sqrt + 1
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnroot : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by simpa using hnr)
  have hs : (n.sqrt : ℝ)^2 ≤ n := by
    rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hroot := Real.le_sqrt_of_sq_le hs
  have hmc : (m:ℝ) = (n.sqrt:ℝ)+1 := by simp [m]
  have hm : (m:ℝ) ≤ 2*Real.sqrt n := by linarith
  have hsize : n ≤ (tile m).card := by rw [tile_card,sq];exact (Nat.lt_succ_sqrt n).le
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨S,hcard,(remove_le α hS).trans ?_⟩
  let r : ℝ := ((tile m \ S).card:ℝ)
  have hr : r + n = (m:ℝ)^2 := by
    have hh := card_sdiff_add_card_eq_card hS
    rw [hcard,tile_card] at hh
    unfold r
    exact_mod_cast hh
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hr3 : r ≤ 3 * Real.sqrt n := by nlinarith
  have hcost := mul_le_mul_of_nonneg_right hm (cost_nonneg α)
  have hmass := mul_le_mul_of_nonneg_right hr3 (mass_nonneg α)
  have hbulk := (mul_le_mul_of_nonneg_left (le_abs_self (bulk α)) hr0).trans
    (mul_le_mul_of_nonneg_right hr3 (abs_nonneg _))
  have he := (abs_le.mp (patch_error α m)).1
  change patch α m / 2 + r * mass α ≤ _
  unfold surfaceC
  rw [← hr] at he
  linarith

theorem finite_N_surface_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ S : Finset P, S.card = n ∧
      (∀ T : Finset P, T.card = n → energy alphaStar S ≤ energy alphaStar T) ∧
      excess alphaStar S ≤ C * Real.sqrt n := by
  refine ⟨surfaceC alphaStar, add_nonneg (cost_nonneg _)
    (mul_nonneg (by norm_num) (add_nonneg (mass_nonneg _) (abs_nonneg _))),?_⟩
  intro n
  obtain ⟨S,hs,hmin⟩ := LJ_minimum n
  obtain ⟨T,ht,hup⟩ := trial n alphaStar
  refine ⟨S,hs,hmin,?_⟩
  rw [excess,hs]
  linarith [hmin T ht]

end WindowAudit
