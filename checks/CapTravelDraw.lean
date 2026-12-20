import CapKnotMove
import CapSliceRank
import CapTravelSpeed
import CapTravelStrip
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

open Knothe

theorem paint_continuous (h : Hex K) :
    Continuous (fun p : ℝ × Pt => sectorDraw (moving K p.1) p.2) := by
  have hn : Continuous (fun p : ℝ × Pt => (p.2.2,p.1)) := by fun_prop
  have hx : Continuous (fun p : ℝ × Pt => X K p.2.2 p.1) := by
    simpa only [Function.comp_def] using h.joint_X.comp hn
  have hy : Continuous (fun p : ℝ × Pt => Y K p.2.2 p.1) := by
    simpa only [Function.comp_def] using h.joint_Y.comp hn
  have he : (fun p : ℝ × Pt => sectorDraw (moving K p.1) p.2) = fun p =>
      ((1-p.2.1)*wall (Y K p.2.2 p.1)+p.2.1*X K p.2.2 p.1,Y K p.2.2 p.1) :=
    funext fun p => sectorDraw_move K p.1 p.2
  rw [he]
  have hc : Continuous wall := by unfold wall; fun_prop
  have h₁ : Continuous (fun p : ℝ × Pt => p.2.1) := by fun_prop
  exact (((continuous_const.sub h₁).mul (hc.comp hy)).add (h₁.mul hx)).prodMk hy

theorem interpolate (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ho : (X K s v-X K s u)^2 + (Y K s v-Y K s u)^2 ≤ C)
    (hi : 4*(Y K s v-Y K s u)^2 ≤ C) :
    norm2 (sectorDraw (moving K v) (r,s) - sectorDraw (moving K u) (r,s)) ≤ C := by
  have hp : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have he : (wall (Y K s v)-wall (Y K s u))^2 +
      (Y K s v-Y K s u)^2 ≤ C := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (Y K s v) (Y K s u)) 2
    rw [sq_abs,sq_abs] at ha
    unfold wall
    rw [← mul_sub,mul_pow,Span.k_sq]
    linarith only [hi,ha]
  rw [sectorDraw_move,sectorDraw_move]
  simp only [← show ∀ y, wall y = √3*|y| from fun _ => rfl,norm2,dot,Prod.fst_sub,Prod.snd_sub]
  have hh := mul_nonneg (mul_nonneg hr.1 hp) (sq_nonneg
    (wall (Y K s v)-wall (Y K s u) - (X K s v-X K s u)))
  have h₀ : 0 ≤ r := hr.1
  linear_combination (1-r)*he + r*ho + hh

theorem Track.close (h : Track K s M) (hr : r ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    norm2 (sectorDraw (moving K v) (r,s) - sectorDraw (moving K u) (r,s)) ≤ (16/27*M*|v-u|)^2 :=
  interpolate hr (h.outside u v) (h.vertical u v)

theorem Shell.far (h : Shell K M) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    norm2 (sectorDraw (moving K v) (r,s) - sectorDraw (moving K u) (r,s)) ≤ (M/5)^2 := by
  obtain ⟨ho,hi⟩ := h.span hs u v
  apply interpolate hr ho
  have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hh
  linarith only [hh]

end Travel

end PlanarLJ.Cap
