import CapSliceTarget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {B : Bulk ℝ} {S : Surface ℝ} {u : Pt} {a y x : ℝ}

/-- The hypotheses on the body used in the slice geometry. -/
structure Hex (K : Set Pt) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  symmetric : Body.Symmetric K
  positive : 0 < volume.real K

def reach (K : Set Pt) := 2*high (K ∩ sector)
def right (K : Set Pt) (y : ℝ) := Real.sqrt 3 * |y| + width (K ∩ sector) y

theorem sector_convex : Convex ℝ sector := by
  intro x hx y hy a b ha hb _
  change Real.sqrt 3 * |x.2| ≤ x.1 at hx
  change Real.sqrt 3 * |y.2| ≤ y.1 at hy
  change Real.sqrt 3 * |a*x.2 + b*y.2| ≤ a*x.1 + b*y.1
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

theorem hex_wulff (hb : B.correct) (hs : S.correct B Real.sqrt) : Hex {x | wulff S.c x} :=
  ⟨(geometry hs).1,(geometry hs).2.1,symmetric_wulff hb hs.1,(geometry hs).2.2⟩

namespace Hex

theorem rotated (h : Hex K) (hu : unit u) : Hex (rot u '' K) := by
  refine ⟨h.compact.image (rot_continuous u),?_,h.symmetric.rotated hu,
    h.positive.trans_eq (rot_area hu K).symm⟩
  rw [show rot u = ⇑(rotation u) from funext (fun x => (rotation_apply u x).symm)]
  exact h.convex.linear_image _

theorem dilated (h : Hex K) (ha : 0 < a) : Hex (scale a '' K) := by
  have hi : Function.Injective (scale a) := by
    intro p q he
    exact Prod.ext (mul_left_cancel₀ ha.ne' (congrArg Prod.fst he))
      (mul_left_cancel₀ ha.ne' (congrArg Prod.snd he))
  have ho (x : Pt) : advance (scale a x) = scale a (advance x) := by
    ext <;> simp only [advance,spin,scale] <;> ring
  refine ⟨h.compact.image (show Continuous (scale a) by unfold scale; fun_prop),
    h.convex.linear_image (a • LinearMap.id),?_,?_⟩
  · intro p
    have he : ∃ q, scale a q = p := ⟨scale a⁻¹ p,by
      ext <;> simp [scale,← mul_assoc,mul_inv_cancel₀ ha.ne']⟩
    obtain ⟨q,rfl⟩ := he
    change advance (scale a q) ∈ scale a '' K ↔ _
    simp only [ho,Set.mem_image,hi.eq_iff,exists_eq_right]
    exact h.symmetric q
  · have he : unit ((1,0) : Pt) := by norm_num [unit,norm2,dot]
    have hh := scale_rot_area he a K
    simp only [rot,zero_mul,one_mul,sub_zero,zero_add,Prod.mk.eta] at hh
    rw [hh]
    exact mul_pos (sq_pos_of_pos ha) h.positive

theorem sector_compact (h : Hex K) : IsCompact (K ∩ sector) :=
  h.compact.inter_right sector_closed

theorem sector_convexity (h : Hex K) : Convex ℝ (K ∩ sector) :=
  h.convex.inter sector_convex

theorem sector_mass (h : Hex K) : (∫ y, width (K ∩ sector) y) = volume.real K / 6 :=
  (width_integral h.sector_compact).trans (h.symmetric.sector_area h.compact.measure_lt_top.ne)

theorem sector_positive (h : Hex K) : 0 < volume.real (K ∩ sector) := by
  rw [h.symmetric.sector_area h.compact.measure_lt_top.ne]
  exact div_pos h.positive (by norm_num)

theorem advance_mem (h : Hex K) {z : Pt} (hz : z ∈ K) : advance z ∈ K :=
  (h.symmetric z).mpr hz

theorem origin_mem (h : Hex K) : (0:Pt) ∈ K := by
  obtain ⟨x,hx⟩ := nonempty h.positive
  have hn := h.advance_mem (h.advance_mem (h.advance_mem hx))
  rw [advance_three] at hn
  simpa using h.convex hx hn (show 0 ≤ (1:ℝ)/2 by norm_num)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)

end Hex
end PlanarLJ.Cap.Slice
