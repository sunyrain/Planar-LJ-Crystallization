import CapTravelTouch
import CapSliceTilt
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

private def A (r t u : ℝ) := cos (t-u)+r*sin (t-u)
private def B (r t u : ℝ) := r*cos (t-u)-sin (t-u)

private theorem contact (hk : Hex K) (s t r : ℝ)
    (hs : ∀ p ∈ moving K t, p.1+r*p.2 ≤ X K s t + r*Y K s t)
    (hy : HasDerivAt (Y K s) d t) :
    ∃ g : ℝ → ℝ, HasDerivAt g (r*(X K s t-d)-Y K s t) t ∧
      g t = X K s t ∧ ∀ᶠ u in 𝓝 t, X K s u ≤ g u := by
  let p := X K s t + r*Y K s t
  let g := fun u => (p-B r t u*Y K s u)/A r t u
  have hc : HasDerivAt (fun u => cos (t-u)) 0 t := by
    simpa using ((hasDerivAt_id' t).const_sub t).cos
  have hn : HasDerivAt (fun u => sin (t-u)) (-1) t := by
    simpa using ((hasDerivAt_id' t).const_sub t).sin
  have ha : HasDerivAt (A r t) (-r) t := by simpa [A] using hc.add (hn.const_mul r)
  have hb : HasDerivAt (B r t) 1 t := by simpa [B] using (hc.const_mul r).sub hn
  have he : A r t t = 1 := by simp [A]
  have he' : B r t t = r := by simp [B]
  refine ⟨g,?_,?_,?_⟩
  · have hu := ((hb.mul hy).const_sub p).div ha (by rw [he]; norm_num)
    convert hu using 1
    simp only [Pi.mul_apply,he,he']
    unfold p
    ring
  · simp [g,p,he,he']
  · filter_upwards [ha.continuousAt.eventually (lt_mem_nhds (by rw [he]; norm_num :
      0 < A r t t))] with u hu
    apply (le_div_iff₀ hu).mpr
    have hm := hs _ (moving_mem (hk.point_mem s u).1 t)
    simp only [rot,spinAt] at hm
    unfold A B p
    linarith only [hm]

theorem project (hk : Hex K) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hm : ∀ u, (X K s u)^2+(Y K s u)^2 ≤ M^2) (hp : 0 < M)
    (hd : ∀ t, ∃ d, HasDerivAt (Y K s) d t ∧
      Speed.Height (X K s t) (Y K s t) (reach (moving K t)) d)
    (ha : 0 ≤ a) (hu : a^2+b^2 = 1) :
    Touched (fun u => a*X K s u + b*Y K s u) (16/27*M) := by
  intro t
  obtain ⟨d,hy,hv⟩ := hd t
  obtain ⟨r,hr,h₁,h₂⟩ := hk.support_tilt hs t
  obtain ⟨g,hg,he,hh⟩ := contact hk s t r hr hy
  let x := r*(X K s t-d)-Y K s t
  refine ⟨fun u => a*g u+b*Y K s u,a*x+b*d,
    (hg.const_mul a).add (hy.const_mul b),by simp only [he],?_,?_⟩
  · filter_upwards [hh] with u h
    exact add_le_add (mul_le_mul_of_nonneg_left h ha) le_rfl
  apply abs_le_of_sq_le_sq _ (by positivity)
  have ht : x^2+d^2 ≤ (16/27*M)^2 :=
    (hv.speed h₁ h₂).trans (by rw [mul_pow]; gcongr; exact hm t)
  have hl : (a*x+b*d)^2 ≤ x^2+d^2 := by
    linear_combination (x^2+d^2) * hu + sq_nonneg (a*d-b*x)
  exact hl.trans ht

end Travel

end PlanarLJ.Cap
