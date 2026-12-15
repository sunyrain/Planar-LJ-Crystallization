import ArcRounding
import LJ.Localization
open PlanarLJ.Model PlanarLJ.Localization
open Real
noncomputable section
namespace PlanarLJ.RealCheck


def realRad (k : ℤ) := (k:ℝ)/radialUnit

theorem rad_mono {k m : ℤ} (h : k ≤ m) : realRad k ≤ realRad m :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [radialUnit])

theorem ring_pos {C : RingData} (h : circleOK C = true) : 0 < realRad C.rad := by
  simp only [circleOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact div_pos (by exact_mod_cast h.1.1) (by norm_num [radialUnit])

/-- The opening of the intersection of the half-unit disc of a site
of radius r with a test circle. The origin is always skipped. -/
def opening (C : RingData) (r : ℝ) :=
  if 1 ≤ r then arccos ((r^2+(realRad C.rad)^2-1/4)/(2*r*realRad C.rad)) else 0

theorem opening_bounds (C : RingData) (r : ℝ) : 0 ≤ opening C r ∧ opening C r ≤ π := by
  unfold opening
  split
  · exact ⟨arccos_nonneg _,arccos_le_pi _⟩
  · exact ⟨le_rfl,pi_pos.le⟩

private def room (t q : ℤ) (r : ℝ) :=
  (widthUnit:ℝ)^2*(50000^2-(r-t)^2) - (q:ℝ)^2*((r+t)^2-50000^2)

private theorem room_end {l t q : ℤ} (h : fits l t q = true) :
    0 ≤ room t q l := by
  simp only [fits,decide_eq_true_eq] at h
  apply sub_nonneg.mpr
  exact_mod_cast h

private theorem room_interval {l h t q : ℤ} (hl : fits l t q = true)
    (hh : fits h t q = true) {r : ℝ} (ha : realRad l ≤ r) (hb : r ≤ realRad h) :
    0 ≤ room t q (r*radialUnit) := by
  have hp : (0:ℝ) < radialUnit := by norm_num [radialUnit]
  let z := r*(radialUnit:ℝ)
  have h1 : (l:ℝ) ≤ z := (div_le_iff₀ hp).mp ha
  have h2 : z ≤ (h:ℝ) := (le_div_iff₀ hp).mp hb
  change 0 ≤ room t q z
  rcases (h1.trans h2).eq_or_lt with he|he
  · rw [← le_antisymm h1 (h2.trans he.ge)]
    exact room_end hl
  have id : ((h:ℝ)-l)*room t q z =
      ((h:ℝ)-z)*room t q l + (z-l)*room t q h +
        ((h:ℝ)-l)*((h:ℝ)-z)*(z-l)*((widthUnit:ℝ)^2+(q:ℝ)^2) := by unfold room; ring
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  rw [id]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h2) (room_end hl))
    (mul_nonneg (sub_nonneg.mpr h1) (room_end hh)))
    (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr he.le) (sub_nonneg.mpr h2)) (sub_nonneg.mpr h1)) (by positivity))

theorem small_fits {C : RingData} (hc : circleOK C = true) {l h q : ℤ} (hq : 0 ≤ q)
    (hl : fits l C.rad q = true) (hh : fits h C.rad q = true)
    {r : ℝ} (hr : 1 ≤ r) (ha : realRad l ≤ r) (hb : r ≤ realRad h) :
    smallAngle q ≤ opening C r := by
  have hn := room_interval hl hh ha hb
  have hp : 0 < 2*r*realRad C.rad := by
    have := ring_pos hc
    have : 0 < r := by linarith
    positivity
  have hQ : (0:ℝ) < widthUnit := by norm_num [widthUnit]
  have hd : (0:ℝ) < (widthUnit:ℝ)^2+(q:ℝ)^2 := by positivity
  have h₁ : 0 ≤ smallAngle q := mul_nonneg (by norm_num)
    (arctan_nonneg.mpr (div_nonneg (by exact_mod_cast hq) hQ.le))
  have h₂ : smallAngle q ≤ π := by unfold smallAngle; linarith [arctan_lt_pi_div_two ((q:ℝ)/widthUnit)]
  rw [opening,if_pos hr,← arccos_cos h₁ h₂]
  apply arccos_le_arccos
  rw [(chart_fractions q).1, div_le_div_iff₀ hp hd]
  simp only [realRad,radialUnit,Int.cast_ofNat] at hn ⊢
  unfold room at hn
  linarith only [hn]

def massAt (C : RingData) (r θ : ℝ) := arcMass C.poly θ (opening C r)
def allMass (cs : List RingData) (r θ : ℝ) := vsum cs (fun C => massAt C r θ)

theorem massAt_pos {C : RingData} (hc : circleOK C = true) (r θ : ℝ) :
    0 ≤ massAt C r θ := arc_pos hc _ (opening_bounds _ _).1

theorem minor_sound {C : RingData} (hc : circleOK C = true) {l h : ℤ} {r : ℝ}
    (hr : 1 ≤ r) (hl : realRad l ≤ r) (hh : r ≤ realRad h) (q : ℕ) (θ : ℝ) :
    (arcMinor l h C q).val (cos θ) ≤ massAt C r θ := by
  rw [arcMinor]
  split
  · rename_i hfit
    have h₀ : 0 ≤ C.poly.a := by
      simp only [circleOK,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact hc.1.2
    have hq : (0:ℤ) ≤ ↑q := Int.natCast_nonneg q
    exact (tiny_lower C.poly h₀ hq θ).trans
      (arc_mono hc θ (small_fits hc hq hfit.2.2.1 hfit.2.2.2 hr hl hh))
  · rw [cubic_zero]
    exact massAt_pos hc r θ

theorem credits_sound {cs : List RingData} (hc : cs.all circleOK = true) {l h : ℤ}
    {r : ℝ} (hr : 1 ≤ r) (hl : realRad l ≤ r) (hh : r ≤ realRad h) (qs : List ℕ) (θ : ℝ) :
    (credits l h cs qs).val (cos θ) ≤ allMass cs r θ := by
  unfold allMass
  induction cs generalizing qs with
  | nil => simp [credits,cubic_zero,vsum]
  | cons C cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hc
    change _ ≤ massAt C r θ + vsum cs (fun D => massAt D r θ)
    cases qs with
    | nil =>
      have h := ih hc.2 []
      cases cs <;> simp only [credits,cubic_zero] at h ⊢ <;> exact add_nonneg (massAt_pos hc.1 r θ) h
    | cons q qs =>
      rw [credits,cubic_add]
      exact add_le_add (minor_sound hc.1 hr hl hh q θ) (ih hc.2 qs)

end PlanarLJ.RealCheck
