import CapTravelLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

private theorem norm_project (hx : 0 ≤ x)
    (h : ∀ a b : ℝ, 0 ≤ a → a^2+b^2=1 → a*x + b*y ≤ C) :
    x^2+y^2 ≤ C^2 := by
  rcases eq_or_lt_of_le (show 0 ≤ x^2+y^2 by positivity) with he|he
  · rw [← he]
    exact sq_nonneg _
  let L := √(x^2+y^2)
  have hp : 0 < L := sqrt_pos.mpr he
  have hs : L^2 = x^2+y^2 := sq_sqrt he.le
  have hh := h (x/L) (y/L) (by positivity) (by
    rw [div_pow,div_pow,← add_div,hs,div_self he.ne'])
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,← sq,← sq,← hs,
    sq,mul_div_cancel_right₀ _ hp.ne'] at hh
  exact hs.symm.le.trans (pow_le_pow_left₀ hp.le hh 2)

theorem chord (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b : ℝ, 0 ≤ a → a^2+b^2=1 → Touched (fun t => a*f t+b*g t) C)
    (u v : ℝ) :
    (f v-f u)^2+(g v-g u)^2 ≤ (C*|v-u|)^2 := by
  have he (u v) (hx : f u ≤ f v) : (f v-f u)^2+(g v-g u)^2 ≤ (C*|v-u|)^2 := by
    apply norm_project (sub_nonneg.mpr hx)
    intro a b ha hu
    have hi := (h a b ha hu).bound (by fun_prop) u v
    linarith only [hi]
  rcases le_total (f u) (f v) with ha|ha
  · exact he _ _ ha
  rw [sub_sq_comm (f v),sub_sq_comm (g v),abs_sub_comm]
  exact he _ _ ha

structure Track (K : Set Pt) (s M : ℝ) : Prop where
  body : Hex K
  share : s ∈ Set.Ioo (0:ℝ) 1
  pos : 0 < M
  outer : ∀ u, (X K s u)^2+(Y K s u)^2 ≤ M^2
  first : Continuous (X K s)
  second : Continuous (Y K s)
  speed : ∀ t, ∃ d, HasDerivAt (Y K s) d t ∧
    Speed.Height (X K s t) (Y K s t) (reach (moving K t)) d

theorem Track.outside (h : Track K s M) (u v : ℝ) :
    (X K s v-X K s u)^2+(Y K s v-Y K s u)^2 ≤ (16/27*M*|v-u|)^2 :=
  chord h.first h.second (fun _ _ ha hu => project h.body h.share h.outer h.pos h.speed ha hu) u v

theorem Track.vertical (h : Track K s M) (u v : ℝ) :
    4*(Y K s v-Y K s u)^2 ≤ (16/27*M*|v-u|)^2 := by
  have ht : Touched (Y K s) (8/27*M) := by
    intro t
    obtain ⟨d,hh,hd⟩ := h.speed t
    have hp := h.pos
    refine ⟨Y K s,d,hh,rfl,Eventually.of_forall (fun _ => le_rfl),?_⟩
    apply abs_le_of_sq_le_sq _ (by positivity)
    linarith only [hd.vertical,h.outer t,sq_nonneg M]
  have hh : |Y K s v-Y K s u| ≤ 8/27*M*|v-u| := by
    have hl := ht.bound h.second v u
    rw [abs_sub_comm] at hl
    exact abs_sub_le_iff.mpr ⟨ht.bound h.second u v,hl⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  linarith only [he]

end Travel

end PlanarLJ.Cap
