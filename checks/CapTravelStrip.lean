import CapSliceMotion
import CapSpan
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Travel
open Slice Body Real
variable {M x y u v s r t a b C d : ℝ} {K : Set Pt} {f g : ℝ → ℝ}

structure Shell (K : Set Pt) (M : ℝ) : Prop where
  body : Hex K
  pos : 0 < M
  inside : ∀ p : Pt, norm2 p ≤ 3/4*M^2 → p ∈ K
  outside : ∀ p ∈ K, norm2 p ≤ M^2

theorem wulff_shell {B : Bulk ℝ} {S : Surface ℝ} (hb : B.correct)
    (hs : S.correct B Real.sqrt) : Shell {x | wulff S.c x} (radius S.c) := by
  have hp := radius_pos hs
  refine ⟨hex_wulff hb hs,hp,fun p h => Body.inner hb hs ?_,fun p h => ?_⟩
  · apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,div_pow,Span.k_sq]
    linarith only [h]
  · exact (sqrt_le_iff.mp (Body.outer hs h)).2

theorem Shell.turn (h : Shell K M) (t : ℝ) : Shell (moving K t) M := by
  have hu : norm2 (spinAt t) = 1 := spin_unit _
  refine ⟨h.body.moved t,h.pos,?_,?_⟩
  · intro p hp
    refine ⟨_,h.inside (Rim.axes (spinAt t) p) ?_,Rim.rot_axes (spin_unit t) p⟩
    have he := normRot (spinAt t) (Rim.axes (spinAt t) p)
    rw [Rim.rot_axes (spin_unit t),hu,one_mul] at he
    exact he.ge.trans hp
  · rintro _ ⟨p,hp,rfl⟩
    rw [normRot,hu,one_mul]
    exact h.outside p hp

theorem Shell.strip (h : Shell K M) :
    Span.Strip M (width (K ∩ sector)) (-(reach K/2)) (reach K/2) := by
  have hp := h.body.reach_pos
  refine ⟨h.body.sector_target,h.pos,by linarith only [hp],by positivity,
    width_nonneg _,?_,?_,?_⟩
  · intro y
    change 3/4*M^2 ≤ right K y ^ 2 + y^2
    by_contra! he
    let x := √(3/4*M^2-y^2)
    have hx : x^2 = 3/4*M^2-y^2 := sq_sqrt (by nlinarith only [he,sq_nonneg (right K y)])
    have hm := h.inside (x,y) (by simp only [norm2,dot,← sq]; linarith only [hx])
    have hx₀ : 0 ≤ x := sqrt_nonneg _
    linarith only [pow_le_pow_left₀ hx₀ (h.body.le_right hm) 2,he,hx]
  · intro y hy
    have ho := h.outside _ (h.body.right_mem (abs_le.mpr hy)).1
    change right K y ^ 2 + y^2 ≤ M^2
    simpa only [norm2,dot,← sq] using ho
  · intro y hy
    exact width_outside h.body.sector_compact (by rw [h.body.level_eq]; exact hy)

theorem Shell.span (h : Shell K M) (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    (X K s v-X K s u)^2+(Y K s v-Y K s u)^2 ≤ (M/5)^2 ∧
      |Y K s v-Y K s u| ≤ M/10 :=
  (h.turn v).strip.span (h.turn u).strip
    ((h.body.rows_mass v).trans (h.body.rows_mass u).symm)
    (abs_le.mp (h.body.Y_bound s v)) (abs_le.mp (h.body.Y_bound s u))
    ((h.body.Y_order hs v).trans (h.body.Y_order hs u).symm)

end Travel

end PlanarLJ.Cap
