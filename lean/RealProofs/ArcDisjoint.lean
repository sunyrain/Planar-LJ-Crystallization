import ArcWidth
import JointLebesgue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Real
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- The half factor matches arcMass in ArcMass.lean. -/
theorem interval_budget (L U : Pt → ℝ) (F : ℝ → ℝ) (hm : Monotone F)
    {X : Config ℝ} (hn : X.Nodup)
    (disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → L x < U x → L y < U y →
      U x ≤ L y ∨ U y ≤ L x) {a b : ℝ} (hab : a ≤ b)
    (contain : ∀ x ∈ X, L x < U x → a ≤ L x ∧ U x ≤ b) :
    vsum X (fun x => (F (U x)-F (L x))/2) ≤ (F b-F a)/2 := by
  suffices aux : ∀ n : ℕ, ∀ Y : Config ℝ, Y.length = n → Y.Nodup → (∀ x ∈ Y, x ∈ X) →
      ∀ c : ℝ, c ≤ b → (∀ x ∈ Y, L x < U x → c ≤ L x ∧ U x ≤ b) →
        vsum Y (fun x => (F (U x)-F (L x))/2) ≤ (F b-F c)/2 from
    aux X.length X rfl hn (fun _ h => h) a hab contain
  intro n
  induction n with
  | zero =>
    intro Y he _ _ c hc _
    rw [List.length_eq_zero_iff.mp he]
    change 0 ≤ _
    linarith only [hm hc]
  | succ n ih =>
    intro Y he hy hs c hc hcy
    by_cases hp : ∃ x ∈ Y, L x < U x
    · obtain ⟨x,hx,ht,hmin⟩ := minSite Y _ L hp
      obtain ⟨Z,hperm⟩ := permSite hx
      have hlen := hperm.length_eq
      rw [List.length_cons,he] at hlen
      obtain ⟨hne,hnz⟩ := List.nodup_cons.mp (hperm.nodup_iff.mp hy)
      have hsub : ∀ y ∈ Z, y ∈ Y := fun _ m => hperm.mem_iff.mpr (List.mem_cons_of_mem _ m)
      obtain ⟨hl,hu⟩ := hcy x hx ht
      have hprev := ih Z (by omega) hnz (fun y m => hs y (hsub y m)) (U x) hu (by
        intro y m hy'
        have hy₀ := hsub y m
        have hxy : x ≠ y := by intro ex; subst y; exact hne m
        have h1 := disj x (hs x hx) y (hs y hy₀) hxy ht hy'
        have h2 := hmin y hy₀ hy'
        exact ⟨h1.resolve_right (by linarith),(hcy y hy₀ hy').2⟩)
      rw [vsumPerm hperm]
      change (F (U x)-F (L x))/2 + vsum Z _ ≤ _
      linarith only [hm hl,hprev]
    · have h0 := sumCompare Y (fun x => (F (U x)-F (L x))/2) (fun _ => 0) (by
        intro x hx
        have hh : U x ≤ L x := le_of_not_gt fun g => hp ⟨x,hx,g⟩
        linarith only [hm hh])
      rw [sum_zero] at h0
      linarith only [h0,hm hc]

def distance0 (x : Pt) := ‖asComplex x‖
def theta (x : Pt) := Complex.arg (asComplex x)
def alongCircle (t s : ℝ) : Pt := (t*cos s,t*sin s)

theorem radial_identity (x : Pt) : distance0 x ^ 2 = d2 origin x := by
  have e := complex_dist origin x
  rw [show asComplex origin = 0 from rfl,zero_sub,norm_neg] at e
  rw [distance0,e,Real.sq_sqrt (show 0 ≤ d2 origin x from normNonnegative _)]

theorem radial_xy (x : Pt) :
    distance0 x * cos (theta x) = x.1 ∧ distance0 x * sin (theta x) = x.2 :=
  ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩

theorem circular_distance (t s : ℝ) (x : Pt) :
    d2 x (alongCircle t s) = distance0 x^2+t^2-2*distance0 x*t*cos (s-theta x) := by
  obtain ⟨h₁,h₂⟩ := radial_xy x
  have h := radial_identity x
  simp only [d2,csub,origin,norm2,dot,alongCircle,cos_sub] at h ⊢
  linarith only [h,congrArg (fun y => y*t*cos s) h₁,congrArg (fun y => y*t*sin s) h₂,
    congrArg (fun y : ℝ => y*t^2) (sin_sq_add_cos_sq s)]

def arcLeft (C : RingData) (x : Pt) := theta x-opening C (distance0 x)
def arcRight (C : RingData) (x : Pt) := theta x+opening C (distance0 x)

theorem in_open_disc {C : RingData} (hc : circleOK C = true) {s : ℝ} {x : Pt}
    (hl : arcLeft C x < s) (hh : s < arcRight C x) :
    d2 x (alongCircle (realRad C.rad) s) < 1/4 := by
  unfold arcLeft at hl
  unfold arcRight at hh
  have hp : 0 < opening C (distance0 x) := by linarith
  have ha : |s - theta x| < opening C (distance0 x) := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hu := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (opening_bounds _ _).2 ha
  rw [Real.cos_abs] at hu
  rw [circular_distance]
  rw [opening] at hp hu
  split at hp
  · rename_i hr
    rw [if_pos hr] at hu
    have ht := ring_pos hc
    have hden : 0 < 2*distance0 x*realRad C.rad := by
      have : 0 < distance0 x := by linarith
      positivity
    have h₁ : -1 ≤ (distance0 x^2+(realRad C.rad)^2-1/4)/(2*distance0 x*realRad C.rad) := by
      apply le_trans (by norm_num : (-1:ℝ) ≤ 0)
      exact div_nonneg (by nlinarith [sq_nonneg (realRad C.rad)]) hden.le
    have h₂ : (distance0 x^2+(realRad C.rad)^2-1/4)/(2*distance0 x*realRad C.rad) ≤ 1 :=
      le_of_not_gt (fun h => hp.ne' (Real.arccos_eq_zero.mpr h.le))
    rw [Real.cos_arccos h₁ h₂] at hu
    linarith only [(div_lt_iff₀ hden).mp hu]
  · linarith

theorem no_arc_overlap {C : RingData} (hc : circleOK C = true) {X : Config ℝ}
    (hs : Sep 1 X) {x y : Pt} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    {s z : ℝ} (he : alongCircle (realRad C.rad) s = alongCircle (realRad C.rad) z)
    (h₁ : arcLeft C x < s) (h₂ : s < arcRight C x)
    (h₃ : arcLeft C y < z) (h₄ : z < arcRight C y) : False := by
  have ha := in_open_disc hc h₁ h₂
  have hb := in_open_disc hc h₃ h₄
  rw [he] at ha
  rw [distSymm] at hb
  linarith only [ha,hb,hs.2 x hx y hy hne,Window.triangleSq x (alongCircle (realRad C.rad) z) y]

end PlanarLJ.RealCheck
