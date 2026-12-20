import CapGap
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {X Y : Config ℝ} {r : ℝ} {p u v : Pt}

/-- Compare the attraction across an exposed contact with the attractive
part of a bond incident to that contact. The variables are the two
inverse sixth powers in units of the pair-minimizing distance. -/
private theorem ratio_bonus {a b : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hb : 0 ≤ b)
    (h : b ≤ 32*(1+b)*a) :
    a^2-2*a < 127/4608 * min 0 (b^2-2*b) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 127/4608),lt_min_iff]
  refine ⟨by nlinarith,?_⟩
  by_cases hl : 1/64 ≤ a
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2-a-1/64 by linarith),
      sq_nonneg (b-1)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+b by linarith)
  have hh := mul_pos (show 0 < (1+b)*a by positivity) (sub_pos.mpr (not_le.mp hl))
  linarith only [h,hh,mul_nonneg hb (sq_nonneg (b-1/2))]

/-- If p touches the disc at u, the sixth power of the distance to
another centre z is at most 32 times the sum of the sixth powers. -/
private theorem shift_bonus (hr : 0 < r) (ha : r^6 = alpha B)
    (ht : d2 p u = r^2) {z : Pt} (hz : r^2 ≤ d2 p z) :
    lj (alpha B) (d2 p z) < 127/4608 * min 0 (lj (alpha B) (d2 u z)) := by
  have h₀ : 0 < d2 p z := lt_of_lt_of_le (sq_pos_of_pos hr) hz
  have h₁ : 0 < alpha B := ha ▸ pow_pos hr _
  have hs : 0 ≤ d2 u z := by unfold d2 norm2 dot csub; dsimp; nlinarith
  apply ratio_bonus (by positivity) _ (by positivity)
  · by_cases hn : u = z
    · subst z
      rw [show d2 u u = 0 by simp [d2,norm2,dot,csub]]
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
      positivity
    have hh : d2 p z ≤ 2*d2 p u + 2*d2 u z := by
      simp only [d2,csub,norm2,dot]
      linarith only [sq_nonneg (p.1-2*u.1+z.1),sq_nonneg (p.2-2*u.2+z.2)]
    rw [ht] at hh
    have hp := pow_le_pow_left₀ h₀.le hh 3
    have hd := mul_nonneg (add_nonneg (sq_nonneg r) hs) (sq_nonneg (r^2-d2 u z))
    have h₂ := squarePos u z hn
    field_simp
    linarith only [ha,hp,hd]
  rw [div_le_one (by positivity),← ha,show 6 = 2*3 from rfl,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hz 3

/-- On the multiset of shifts, the row and column through one contact
recover the two incident stars. The common diagonal term is zero. -/
private theorem shift_stars {x y : Pt} (hx : x ∈ X) (hy : y ∈ Y) :
    vsum (shifts X Y) (fun z => min 0 (lj (alpha B) (d2 (csub x y) z))) ≤
      vsum X (pair B x) + vsum Y (pair B y) := by
  let f (a b : Pt) := min 0 (lj (alpha B) (d2 (csub x y) (csub a b)))
  have row : vsum Y (f x) ≤ vsum Y (pair B y) := by
    apply sumCompare
    intro b _
    by_cases h : y = b
    · rw [pair,if_pos h]
      exact min_le_left _ _
    rw [pair,if_neg h]
    apply le_trans (min_le_right _ _)
    have hd : d2 (csub x y) (csub x b) = d2 y b := by
      simp only [d2,csub,norm2,dot]
      ring
    rw [hd]
  have col (a : Pt) : vsum Y (f a) ≤ pair B x a := by
    apply le_trans (crossBoundMember Y (f a) (fun _ _ => min_le_left _ _) hy)
    by_cases h : x = a
    · rw [pair,if_pos h]
      exact min_le_left _ _
    rw [pair,if_neg h]
    apply le_trans (min_le_right _ _)
    simp only [d2,csub,norm2,dot,sub_sub_sub_cancel_right,le_refl]
  obtain ⟨Z,hz⟩ := permSite hx
  rw [shift_sum,vsumPerm hz,vsumPerm hz (pair B x)]
  change vsum Y (f x) + vsum Z (fun a => vsum Y (f a)) ≤
    pair B x x + vsum Z (pair B x) + vsum Y (pair B y)
  rw [show pair B x x = 0 by simp [pair]]
  linarith only [row,sumCompare Z (fun a => vsum Y (f a)) (pair B x) (fun a _ => col a)]


/-- Two distinct exposed contacts and a total incident attraction of
at least two force a uniform gain even if the second contact lies in
one of the two stars. Repeated shifts are kept with multiplicity. -/
theorem star_contact (hr : 0 < r) (ha : r^6 = alpha B)
    (hu : u ∈ shifts X Y) (hv : v ∈ shifts X Y) (hne : u ≠ v)
    (h₁ : d2 p u = r^2) (h₂ : d2 p v = r^2)
    (hall : ∀ z ∈ shifts X Y, r^2 ≤ d2 p z) (hn : 2 < X.length * Y.length)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, vsum X (pair B x) + vsum Y (pair B y) ≤ -2) :
    (∀ x ∈ X, ∀ z ∈ Y.map (plusP p), x ≠ z) ∧
      coupling B X (Y.map (plusP p)) < -(2+127/4608) := by
  have hd := (contact_sum hr ha hu hv hne h₁ h₂ hall).1
  refine ⟨hd,?_⟩
  let f (z : Pt) := lj (alpha B) (d2 p z)
  let g (z : Pt) := min 0 (lj (alpha B) (d2 u z))
  have hf : coupling B X (Y.map (plusP p)) = vsum (shifts X Y) f := by
    rw [shift_sum,coupling]
    apply vsumCongr
    intro x hx
    rw [sumMap]
    apply vsumCongr
    intro y hy
    rw [pair,if_neg (hd x hx _ (List.mem_map_of_mem hy)),shift_distance]
  have hg : vsum (shifts X Y) g ≤ -2 := by
    obtain ⟨x,hx,y,hy,he⟩ := mem_shifts.mp hu
    unfold g
    rw [← he]
    exact (shift_stars hx hy).trans (hs x hx y hy)
  have ht (z : Pt) (hz : z ∈ shifts X Y) : f z - 127/4608*g z < 0 :=
    sub_neg.mpr (shift_bonus hr ha h₁ (hall z hz))
  have hc := (double_sum hu hv hne ht).2 (by rwa [shift_count])
  have hu' : f u = -1 := by unfold f; rw [h₁,sq,ljContact hr ha]
  have hv' : f v = -1 := by unfold f; rw [h₂,sq,ljContact hr ha]
  have h₀ : g u = 0 := by simp [g,lj,d2,csub,norm2,dot]
  have hl : -1 ≤ g v := by
    unfold g lj
    exact le_min (by norm_num) (by nlinarith [sq_nonneg (alpha B/(d2 u v)^3 - 1)])
  rw [sumSub,sum_mul,hu',hv',h₀] at hc
  rw [hf]
  linarith only [hg,hc,hl]

end PlanarLJ.Cap
