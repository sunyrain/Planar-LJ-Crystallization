import SpecGrid
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap


private theorem mark_prod (s : ℝ) :
    principal s = ∏ a ∈ marks.toFinset, |2*Real.sin (Real.pi/36*(s-(a:ℝ)))|^2 := by
  have he : residues = marks.toFinset.image (fun a : ℕ => (a:ℤ)) := by decide +kernel
  unfold principal
  rw [he,Finset.prod_image (by intro a _ b _ h; exact Int.ofNat_injective h)]
  simp only [Int.cast_natCast,sq_abs]

private theorem marked (j : ℕ) (hj : j < 72) : pick j % 36 ∈ marks.toFinset := by
  have h := (grid_check ⟨j,hj⟩).2.1
  change (pick j:ℤ) % 36 ∈ residues at h
  have he : residues = marks.toFinset.image (fun a : ℕ => (a:ℤ)) := by decide +kernel
  rw [he,← show ((pick j % 36:ℕ):ℤ) = (pick j:ℤ) % 36 by exact Int.natCast_emod _ _] at h
  obtain ⟨a,ha,heq⟩ := Finset.mem_image.mp h
  exact Int.ofNat_injective heq ▸ ha

private theorem rescale {U X D : ℝ} (hd : 0 < D)
    (h : U * D^30 ≤ 14365*X^2) :
    U / 10^7 ≤ 0.0014365 * (X / D^15)^2 := by
  rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (by positivity)]
  norm_num
  linarith only [h]

set_option maxHeartbeats 600000 in
/-- Rational certificate on each half-unit strip. -/
theorem half_strip {j : ℕ} (hj : j < 72) {z : ℝ}
    (hl : j ≤ 2*z) (hu : 2*z ≤ j+1) :
    (floorNum j:ℝ) / 10^7 * (z-pick j)^2 ≤ 0.0014365*principal z := by
  let S := marks.toFinset
  let q := fun a : ℕ => (num j a:ℝ) / denom
  let C := fun a : ℕ => if a = pick j % 36 then |z-(pick j:ℝ)| else 1
  have hp : (∏ a ∈ S, (q a*C a)^2) ≤ principal z := by
    rw [mark_prod]
    apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
    intro a ha
    have hb : ∀ i ∈ marks.toFinset, i < 36 := by decide
    exact pow_le_pow_left₀ (by split <;> positivity) (factor hj (hb _ ha) hl hu) _
  have hc : ∏ a ∈ S, C a = |z-pick j| := by
    unfold C
    rw [Finset.prod_ite_eq' S (pick j % 36) (fun _ => |z-(pick j:ℝ)|),if_pos (marked j hj)]
  have hq : ∏ a ∈ S, q a = (raw j:ℝ) / (denom:ℝ)^15 := by
    unfold q S raw
    rw [Finset.prod_div_distrib,Finset.prod_const,show marks.toFinset.card = 15 by decide,
      ← List.prod_toFinset _ (by decide : marks.Nodup)]
    push_cast
    rfl
  rw [Finset.prod_pow,Finset.prod_mul_distrib,hq,hc,mul_pow,sq_abs] at hp
  have h₀ : floorNum j * denom^30 ≤ 14365 * raw j ^ 2 :=
    (grid_check ⟨j,hj⟩).2.2.2.2.2.2
  have h₁ : (floorNum j:ℝ) * (denom:ℝ)^30 ≤ 14365*(raw j:ℝ)^2 := by exact_mod_cast h₀
  have h₂ := rescale (by norm_num [denom] : (0:ℝ) < denom) h₁
  linarith only [hp,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (z-(pick j:ℝ)))]

private theorem translate (z : ℝ) (k : ℕ) : principal (z+36*k) = principal z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z+36*(↑(k+1):ℝ) = (z+36*k)+36 by push_cast; ring,principal_period,ih]

def barrier (s : ℝ) : ℝ := if s < 23 then 0.0017 else 0.000018

private theorem close_nodes : ∀ j : Fin 72, 29 ≤ j.val → j.val < 46 →
    16 ≤ pick j ∧ pick j ≤ 21 := by decide +kernel

set_option maxHeartbeats 600000 in
/-- The tie at 14.5 uses 16, and the tie at 23 uses 25. No evaluation of
a removable quotient or transcendental endpoint enclosure is needed. -/
theorem periodic_barrier {s : ℝ} (hs : 29/2 ≤ s) :
    ∃ n : ℝ, Node n ∧ (if s < 23 then 29/2 ≤ n ∧ n ≤ 23 else 23 ≤ n) ∧
    barrier s * (s-n)^2 ≤ 0.0014365*principal s := by
  let k := ⌊s/36⌋₊
  let z := s-36*k
  have hz : 0 ≤ z := by
    have h : (k:ℝ) ≤ s/36 := Nat.floor_le (by linarith)
    unfold z
    linarith
  have hz' : z < 36 := by
    have h : s/36 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold z
    linarith
  let j := ⌊2*z⌋₊
  have hl : (j:ℝ) ≤ 2*z := Nat.floor_le (by positivity)
  have hu : 2*z < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 72 := by exact_mod_cast (by linarith : (j:ℝ) < 72)
  obtain ⟨_,hm,ha,hb,hc,hd,_⟩ := grid_check ⟨j,hj⟩
  let n := (pick j:ℝ)+36*k
  refine ⟨n,⟨(pick j:ℤ)+36*k,by unfold n; push_cast; ring,?_⟩,?_,?_⟩
  · rw [Int.add_mul_emod_self_left]
    exact hm
  · unfold n
    split
    · have h0 : k = 0 := by
        by_contra h
        have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        unfold z at hz
        linarith
      have hlo : 29 ≤ j := by
        have : z = s := by simp [z,h0]
        have h : (28:ℝ) < j := by linarith
        exact (by exact_mod_cast h : 28 < j)
      have hhi : j < 46 := by
        have : z = s := by simp [z,h0]
        exact_mod_cast (by linarith : (j:ℝ) < 46)
      have hm' : 16 ≤ pick j ∧ pick j ≤ 21 := close_nodes ⟨j,hj⟩ hlo hhi
      rw [h0,Nat.cast_zero,mul_zero,add_zero]
      constructor <;> linarith [show (16:ℝ) ≤ pick j by exact_mod_cast hm'.1,
        show (pick j:ℝ) ≤ 21 by exact_mod_cast hm'.2]
    · by_cases h : k = 0
      · have : z = s := by simp [z,h]
        have he : 46 ≤ j := by
          have he : (45:ℝ) < j := by linarith
          exact (by exact_mod_cast he : 45 < j)
        have hp : (25:ℝ) ≤ pick j := by exact_mod_cast (show 25 ≤ pick j from hd he)
        linarith [Nat.cast_nonneg (α := ℝ) k]
      · have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        linarith [Nat.cast_nonneg (α := ℝ) (pick j)]
  · have h₀ : barrier s ≤ (floorNum j:ℝ) / 10^7 := by
      unfold barrier floorNum
      split
      · have h0 : k = 0 := by
          by_contra h
          have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
          unfold z at hz
          linarith
        have he : z = s := by simp [z,h0]
        have h1 : 28 < j := by exact_mod_cast (by linarith : (28:ℝ) < j)
        have h2 : j < 46 := by exact_mod_cast (by linarith : (j:ℝ) < 46)
        rw [if_pos (show 29 ≤ j ∧ j < 46 from ⟨h1,h2⟩)]
        norm_num
      · split <;> norm_num
    have he : principal s = principal z := by
      simpa only [z,sub_add_cancel] using translate z k
    rw [he,show s-n = z-pick j by unfold n z; ring]
    exact (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans (half_strip hj hl hu.le)

end PlanarLJ.Spectral
