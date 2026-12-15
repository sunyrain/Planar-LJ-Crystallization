import ArcPacking
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


private theorem remote_site {B : Bulk ℝ} (hb : B.correct)
    {z : Pt} (hz : 121 ≤ d2 origin z) {β : ℝ} (hβ : 0 ≤ β) :
    alpha B * packScore β origin east z ≤ 52 * coeff B origin z := by
  have hn : origin ≠ z := by
    intro h
    rw [← h] at hz
    norm_num [origin,d2,norm2,dot,csub] at hz
  have he : (origin:Pt) ≠ east := by simp [origin,east]
  have ha := alphaPositive B hb
  have h0 : distance0 z ≥ 11 := by
    have h : 0 ≤ distance0 z := norm_nonneg _
    nlinarith only [h,hz,radial_identity z]
  have h1 : -1/11 ≤ angularRatio origin east z ∧ angularRatio origin east z ≤ 1/11 := by
    have h : dot (csub z origin) (csub (east:Pt) origin) = z.1 := by simp [dot,csub,east,origin]
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one (theta z)) (show 0 ≤ distance0 z by linarith)
    have h3 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (theta z)) (show 0 ≤ distance0 z by linarith)
    rw [angularRatio,h,← (radial_xy z).1]
    have hp : 0 < d2 origin z := by linarith
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> nlinarith [radial_identity z]
  have he' := coeffPoly B origin east he
  rw [eastUnit] at he'
  have h4 : alpha B * radialRatio origin east z = coeff B origin z := by
    rw [← coeffRadial (z:=z) B he hn,show coeff B origin east = alpha B by linarith]
  have h5 : 0 ≤ coeff B origin z := coeffPos hb _ _
  have h6 : 0 ≤ alpha B*(β*(radialRatio origin east z)^2*(25+18*angularRatio origin east z)) :=
    mul_nonneg ha.le (mul_nonneg (mul_nonneg hβ (sq_nonneg _)) (by linarith [h1.1]))
  rw [packScore,if_neg hn]
  dsimp only
  linarith only [h4,h6,congrArg (fun x => x*angularRatio origin east z) h4,
    mul_le_mul_of_nonneg_left (show 50+18*angularRatio origin east z ≤ 52 by linarith [h1.2]) h5]

theorem remote_allowance {B : Bulk ℝ} (hb : B.correct) {Y : Config ℝ} (hs : Sep 1 Y)
    (hd : ∀ z ∈ Y, 121 ≤ d2 origin z) {β : ℝ} (hβ : 0 ≤ β) :
    50*vsum Y (packScore β origin east) ≤ 7 := by
  have h₀ := tailEstimate B hb origin (by norm_num : (0:ℝ) < 1) 11 (by decide) Y hs
    (fun z hz => by rw [natR_real]; norm_num; linarith [hd z hz])
  rw [natR_real] at h₀
  norm_num at h₀
  have h₁ := sumCompare Y _ _ (fun z hz => remote_site hb (hd z hz) hβ)
  rw [sum_mul,sum_mul] at h₁
  apply le_of_mul_le_mul_left _ (alphaPositive B hb)
  linarith only [h₀,h₁,alphaPositive B hb]

/-- Full normalized packing without a radial cutoff. The corresponding
bound in units of W is 3932/1250 = 3.1456. -/
theorem full_packing {Y : Config ℝ} (hs : Sep 1 (east::Y)) (ho : origin ∈ Y)
    {β : ℝ} (hβ : 107/40 ≤ β) :
    50*vsum Y (packScore β origin east) ≤ 3932 := by
  obtain ⟨U,V,h,hu,hv⟩ := partition Y (fun z => d2 origin z ≤ 121)
  have hperm : (east::Y).Perm ((east::U) ++ V) := h.cons _
  obtain ⟨su,sv,_,_⟩ := sepPart hs hperm
  have ho' : origin ∈ U := by
    rcases List.mem_append.mp (h.mem_iff.mp ho) with h'|h'
    · exact h'
    · exact False.elim (hv origin h' (by norm_num [origin,d2,norm2,dot,csub]))
  obtain ⟨B,hb⟩ := bulkExists realField
  have h₁ := packing_radius_eleven su ho' hu hβ
  have h₂ := remote_allowance hb sv (fun z hz => (not_le.mp (hv z hz)).le)
    (by linarith : 0 ≤ β)
  rw [vsumPerm h,appendSum]
  linarith only [h₁,h₂]

theorem contact_packing {s β : ℝ} {x y : Pt} {Y : Config ℝ}
    (h : x ≠ y) (hs : Sep s (y::Y)) (ho : x ∈ Y) (hd : d2 x y = s*s) (hβ : 107/40 ≤ β) :
    50*vsum Y (packScore β x y) ≤ 3932 := by
  obtain ⟨h0,h1⟩ := anchorRules h
  have sn := anchorSeparated h hd hs
  rw [List.map_cons,h1] at sn
  have hmem := List.mem_map.mpr (show ∃ p ∈ Y, anchor x y p = origin from ⟨x,ho,h0⟩)
  have hh := full_packing sn hmem hβ
  rw [sumMap] at hh
  simpa only [anchorScore h] using hh

/-- A close pair forces either a high site energy or a large directed force.
The bound applies to every finite configuration with an attained closest pair. -/
theorem interaction_floor {B : Bulk ℝ} {X : Config ℝ} {x y : Pt} {s k : ℝ}
    (hs : Sep s X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hd : d2 x y = s*s)
    (hk : 107/40 ≤ k) (hb : k ≤ coeff B x y) :
    k*(43/25*k-3666/625) + 3/50*vsum X (forceTerm B x (csub y x)) ≤ vsum X (pair B x) := by
  obtain ⟨Y,hperm⟩ := permSite hy
  have hsep : Sep s (y::Y) :=
    ⟨hperm.nodup hs.1,fun a ha b hb => hs.2 a (hperm.mem_iff.mpr ha) b (hperm.mem_iff.mpr hb)⟩
  have hmem := (List.mem_cons.mp (hperm.mem_iff.mp hx)).resolve_left hne
  have ht := contact_packing hne hsep hmem hd (hk.trans hb)
  have h1 := sumScore B hne X
  rw [vsumPerm hperm (packScore (coeff B x y) x y)] at h1
  change 2*coeff B x y*(packScore (coeff B x y) x y y +
    vsum Y (packScore (coeff B x y) x y)) = _ at h1
  rw [fixedContact hne] at h1
  have hp : 0 ≤ 43/25*(coeff B x y+k)-3666/625 := by linarith
  linarith only [h1,mul_nonneg (sub_nonneg.mpr hb) hp,
     mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ coeff B x y)]

theorem parameter_at_distance {B : Bulk ℝ} (hb : B.correct) {x y : Pt} (hne : x ≠ y)
    {s k : ℝ} (hk : 0 ≤ k) (h : k*s^6 ≤ 106091/100000)
    (hd : d2 x y ≤ s^2) : k ≤ coeff B x y := by
  have hu := pow_le_pow_left₀ (squarePos x y hne).le hd 3
  have hβ := coeffPoly B x y hne
  apply le_of_mul_le_mul_left _ (pow_pos (squarePos x y hne) 3)
  linarith only [hβ,(strictRatio hb).1,h,mul_le_mul_of_nonneg_left hu hk]

theorem minimizer_separation {B : Bulk ℝ} (hb : B.correct) {n : ℕ} {m : ℝ}
    (hm : minimum B n m) {X : Config ℝ} (hx : admissible n X) (he : energy B X = m) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (823/1000:ℝ)^2 < d2 x y := by
  intro x hxx y hyy hne
  obtain ⟨s,_,hsep,a,ha,b,hb',hab,he'⟩ := closest realField hx.1 hxx hyy hne
  by_contra! hn
  have hv := parameter_at_distance hb hab (by norm_num : (0:ℝ) ≤ 3414/1000)
    (s:=823/1000) (by norm_num) (by linarith [hsep.2 x hxx y hyy hne])
  have h := interaction_floor hsep ha hb' hab he' (by norm_num) hv
  rw [forceBalance hm hx he ha _] at h
  linarith only [h,siteNonpos B hb hm hx he a ha]

theorem stable_separation {B : Bulk ℝ} (hb : B.correct) {X : Config ℝ} {x y : Pt} {s : ℝ}
    (hs : Sep s X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hd : d2 x y = s*s)
    (h : d2 x y ≤ (857/1000:ℝ)^2) :
    1/125 + 3/50*vsum X (forceTerm B x (csub y x)) < vsum X (pair B x) - eStar B := by
  have hv := parameter_at_distance hb hne (by norm_num : (0:ℝ) ≤ 267789/100000)
    (s:=857/1000) (by norm_num) h
  have hh := interaction_floor hs hx hy hne hd (by norm_num) hv
  linarith only [hh,energyCeiling hb]

theorem deletion_margin {B : Bulk ℝ} (hb : B.correct) {X : Config ℝ} {x y : Pt} {s : ℝ}
    (hs : Sep s X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hd : d2 x y = s*s)
    (h : d2 x y ≤ (855/1000:ℝ)^2) :
    137/1000 + 3/50*vsum X (forceTerm B x (csub y x)) < vsum X (pair B x) - eStar B := by
  have hv := parameter_at_distance hb hne (by norm_num : (0:ℝ) ≤ 27157/10000)
    (s:=855/1000) (by norm_num) h
  have hh := interaction_floor hs hx hy hne hd (by norm_num) hv
  linarith only [hh,energyCeiling hb]

end PlanarLJ.RealCheck
