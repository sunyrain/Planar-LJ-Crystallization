import CapCalBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {B : Bulk ℝ} {S : Surface ℝ} {F : Pt → Pt → Pt} {κ : ℝ} {a b p q v : Pt}

def coord (F : Pt → Pt → Pt) (v q x : Pt) := dot v (F q x)

theorem price_pos (hb : B.correct) (hs : S.correct B Real.sqrt) (a : Pt) (hv : unit v) :
    0 < price S.c a v :=
  (Trace.support_bounds (Body.interior_bound hb hs)
    (Trace.axes_unit (Trace.root_unit _) hv)).1

theorem Family.coord_le (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (ha : unit a) (v x : Pt) : |coord F v a x| ≤ price S.c a v := by
  let e := Trace.root a
  let u := Rim.axes e (F a x)
  have hw : wulff S.c u := H.body _ ha x
  have he : coord F v a x = dot u (Rim.axes e v) := by
    have h : dot v (rot e u) = dot u (Rim.axes e v) := by simp only [dot,Rim.axes,rot,cross]; ring
    rw [show rot e u = F a x from Rim.rot_axes (Trace.root_unit _) _] at h
    exact h
  rw [he]
  refine abs_le.mpr ⟨?_,Trace.support_lower (Body.interior_bound hb hs) hw _⟩
  have hh := Trace.support_lower (Body.interior_bound hb hs)
    ((Body.central hb hs.1 u).mpr hw) (Rim.axes e v)
  rw [show dot (-u) (Rim.axes e v) = -dot u (Rim.axes e v) by
    simp only [dot,Prod.fst_neg,Prod.snd_neg]; ring] at hh
  exact neg_le.mp hh

theorem Family.coord_bound (H : Family S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hq : q = origin ∨ unit q) (hv : unit v) (x : Pt) : |coord F v q x| ≤ 2 := by
  rcases hq with rfl|hq
  · rw [coord,H.zero]; simp [dot,origin]
  exact (H.coord_le hb hs hq _ _).trans
    ((Trace.support_upper hb hs.1 (Body.interior_bound hb hs)
      (Trace.axes_unit (Trace.root_unit q) hv)).le.trans (by norm_num))

theorem dot_diff (b x y : Pt) : dot b (x-y) = dot b x - dot b y := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem proj (hb : unit b) (x y : Pt) :
    √(norm2 (x-y)) ≤ |dot b x-dot b y| + |dot (perp b) x-dot (perp b) y| := by
  simpa only [dot_diff] using norm_bound hb (x-y)

private theorem Family.dif (H : Family S.c κ F) (hv : unit v) (hb : unit b)
    (hp : unit p) (hq : unit q) (x : Pt) :
    |coord F v p x - coord F v q x| ≤ κ *
      (|dot b p-dot b q| + |dot (perp b) p-dot (perp b) q|) := by
  have hd := Trace.dot_le v (F p x-F q x)
  rw [dot_diff,show norm2 v = 1 from hv,Real.sqrt_one,one_mul] at hd
  exact hd.trans ((H.lip _ _ hp hq _).trans (mul_le_mul_of_nonneg_left (proj hb _ _) H.nonneg))

/-- Subtract the field at a single frozen solid label against the
occupation. The residual vanishes at vacuum and at the frozen label.
Its increments are controlled by scalar projections of z-aχ. -/
theorem Family.increment (H : Family S.c κ F) (hB : B.correct) (hs : S.correct B Real.sqrt)
    (ha : unit a) (hb : unit b) (hv : unit v)
    (hp : p = origin ∨ unit p) (hq : q = origin ∨ unit q) (x : Pt) :
    |coord F v p x - coord F v q x| ≤ κ *
      (|residual a b p-residual a b q| + |residual a (perp b) p-residual a (perp b) q|) +
      price S.c a v * |norm2 p-norm2 q| := by
  have ho : norm2 (origin:Pt) = 0 := by norm_num [norm2,dot,origin]
  have hz (w : Pt) : dot w origin = 0 := by simp [dot,origin]
  have h₀ : coord F v origin x = 0 := by rw [coord,H.zero,hz]
  have h₁ (q : Pt) (h : unit q) :
      |coord F v q x| ≤ κ * (|dot b q-dot b a| + |dot (perp b) q-dot (perp b) a|) +
        price S.c a v := by
    rw [← sub_zero (coord F v q x)]
    apply (abs_sub_le _ (coord F v a x) _).trans
    rw [sub_zero]
    exact add_le_add (H.dif hv hb h ha _) (H.coord_le hB hs ha _ _)
  rcases hp with rfl|hp <;> rcases hq with rfl|hq
  · simp
  · simp only [h₀,zero_sub,abs_neg,residual,ho,show norm2 q = 1 from hq,
      zero_smul,one_smul,sub_zero,hz,dot_diff,abs_one,mul_one]
    exact h₁ q hq
  · simp only [h₀,sub_zero,residual,ho,show norm2 p = 1 from hp,
      zero_smul,one_smul,hz,dot_diff,abs_one,mul_one]
    exact h₁ p hp
  rw [show norm2 p = 1 from hp,show norm2 q = 1 from hq,sub_self,abs_zero,mul_zero,add_zero]
  simp only [residual,show norm2 p = 1 from hp,show norm2 q = 1 from hq,
    one_smul,dot_diff,sub_sub_sub_cancel_right]
  exact H.dif hv hb hp hq _

end PlanarLJ.Cap.Calibration
