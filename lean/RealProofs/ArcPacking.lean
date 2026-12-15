import ArcBudget
import ArcRadial
import ArcWitness
open Real
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


private theorem radius_side {Y : Config ℝ} (hs : Sep 1 (east::Y)) (ho : origin ∈ Y)
    {z : Pt} (hz : z ∈ Y) (hne : origin ≠ z) :
    1 ≤ distance0 z ∧ cos (theta z) ≤ distance0 z/2 := by
  have hz' := List.mem_cons_of_mem east hz
  have h1 := hs.2 origin (List.mem_cons_of_mem _ ho) z hz' hne
  have h2 : east ≠ z := by intro h; subst z; exact (List.nodup_cons.mp hs.1).1 hz
  have h3 := hs.2 east List.mem_cons_self z hz' h2
  have he := radial_identity z
  have hr : 1 ≤ distance0 z := by
    have hh : 0 ≤ distance0 z := norm_nonneg _
    nlinarith only [hh,h1,he]
  have hp : 0 < distance0 z := by linarith
  refine ⟨hr,le_of_mul_le_mul_left ?_ hp⟩
  simp only [d2,norm2,dot,csub,east,origin] at h3 he
  linarith only [h3,he,(radial_xy z).1]

theorem score_at_radius {z : Pt} (hne : origin ≠ z) :
    packScore (107/40) origin east z = 25*forceScore (distance0 z) (cos (theta z)) := by
  have h : distance0 z ≠ 0 := by nlinarith [radial_identity z,squarePos _ _ hne]
  have he : dot (csub z origin) (csub east origin) = z.1 := by simp [dot,east,origin,csub]
  rw [packScore, if_neg hne]
  simp only [angularRatio,radialRatio,eastUnit,← radial_identity,he,
    ← (radial_xy z).1,forceScore]
  field_simp
  ring

private theorem point_charge {cs : List RingData} (hc : cs.all circleOK = true)
    {B : List (ℤ × List ℕ)} (hv : bandsOK cs radialUnit (11*radialUnit) B = true)
    {Y : Config ℝ} (hs : Sep 1 (east::Y)) (ho : origin ∈ Y) {z : Pt} (hz : z ∈ Y)
    (hd : d2 origin z ≤ 121) {β : ℝ} (hβ : 107/40 ≤ β) :
    (ampUnit:ℝ)*packScore β origin east z ≤ 25*allMass cs (distance0 z) (theta z) := by
  by_cases hne : origin = z
  · rw [packScore,if_pos hne,mul_zero]
    apply mul_nonneg (by norm_num)
    rw [← sum_zero cs]
    apply sumCompare
    exact fun C hC => massAt_pos (List.all_eq_true.mp hc C hC) _ _
  obtain ⟨hr,hx⟩ := radius_side hs ho hz hne
  have hu : distance0 z ≤ 11 := by nlinarith [radial_identity z]
  have hℓ : realRad radialUnit = 1 := by norm_num [realRad,radialUnit]
  have h₁ : realRad (11*radialUnit) = 11 := by norm_num [realRad,radialUnit]
  have h₂ := bands_sound hc hv hℓ.ge (hℓ.trans_le hr) (hu.trans_eq h₁.symm) hx (by decide)
  have hm := scoreDecreases (x:=origin) (y:=east) (z:=z) (by
    rw [eastUnit]
    nlinarith [radial_identity z]) hβ
  rw [score_at_radius hne] at hm
  linarith only [h₂,mul_le_mul_of_nonneg_left hm (by norm_num [ampUnit] : (0:ℝ) ≤ ampUnit)]

/-- Soundness of the integer certificate, with no bound on the
number of sites and with the weaker parameter bound β ≥ 2.675. -/
theorem circular_packing {cs : List RingData} {qs : List ℕ} {B : List (ℤ × List ℕ)}
    (h : arcCheck cs qs B = true)
    {Y : Config ℝ} (hs : Sep 1 (east::Y)) (ho : origin ∈ Y)
    (hd : ∀ z ∈ Y, d2 origin z ≤ 121) {β : ℝ} (hβ : 107/40 ≤ β) :
    2*vsum Y (packScore β origin east) ≤ 157 := by
  simp only [arcCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hc,hb⟩,hv⟩ := h
  have hall := sumCompare Y _ _ (fun z hz => point_charge hc hv hs ho hz (hd z hz) hβ)
  rw [sum_mul,sum_mul] at hall
  have hl := charged_budget hc hs qs
  have hn : (50:ℝ)*bill cs qs ≤ 157*1000000*ampUnit := by exact_mod_cast hb
  norm_num [ampUnit] at hall hn
  linarith only [hall,hl,hn]

theorem packing_radius_eleven {Y : Config ℝ} (hs : Sep 1 (east::Y)) (ho : origin ∈ Y)
    (hd : ∀ z ∈ Y, d2 origin z ≤ 121) {β : ℝ} (hβ : 107/40 ≤ β) :
    vsum Y (packScore β origin east)/25 ≤ 157/50 := by
  linarith only [circular_packing verified_arcs hs ho hd hβ]

/-- This closes the original real Packing11 goal. -/
theorem packing_eleven : Packing11 ℝ := by
  intro Y hs ho _ hd
  have h := packing_radius_eleven hs ho hd
    (by norm_num [packingParameter] : (107:ℝ)/40 ≤ packingParameter)
  linarith

theorem packing_b : PackingB ℝ := packingFrom11 realField packing_eleven

end PlanarLJ.RealCheck
