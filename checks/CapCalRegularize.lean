import CapCalWeak
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {T U : Pt → Pt} {C D : ℝ} {B : Bulk ℝ} {S : Surface ℝ}
  {F : Pt → Pt → Pt} {κ : ℝ} {p q : Pt}

theorem BoundedMap.project (H : BoundedMap T C) (n : ℕ) (x v : Pt) :
    Integrable (fun y => dot (T y) v * kernelAt n x y) ∧
    dot (mollify n T x) v = ∫ y, dot (T y) v * kernelAt n x y := by
  have hi := (kernel_int H.local_fst (kernel_test n) x).mul_const v.1
  have hj := (kernel_int H.local_snd (kernel_test n) x).mul_const v.2
  have he (y : Pt) : dot (T y) v * kernelAt n x y =
      (T y).1 * kernel n (x-y) * v.1 + (T y).2 * kernel n (x-y) * v.2 := by
    unfold dot kernelAt
    ring
  simp_rw [he]
  refine ⟨hi.add hj,?_⟩
  erw [integral_add hi hj,integral_mul_const,integral_mul_const]
  rfl

theorem BoundedMap.halfspace (H : BoundedMap T C) (n : ℕ) (x v : Pt) {b : ℝ}
    (h : ∀ y, dot (T y) v ≤ b) : dot (mollify n T x) v ≤ b := by
  obtain ⟨hi,he⟩ := H.project n x v
  rw [he]
  apply le_trans (b := ∫ y, b * kernelAt n x y)
  · exact integral_mono hi ((kernelAt_test n x).integrable.const_mul _) fun y =>
      mul_le_mul_of_nonneg_right (h y) (kernelAt_nonneg n x _)
  rw [integral_const_mul,kernelAt_integral,mul_one]

theorem BoundedMap.body (H : BoundedMap T C) {e : Pt} {c : Pt → ℝ}
    (hw : ∀ y, wulff c (Rim.axes e (T y))) (n : ℕ) (x : Pt) :
    wulff c (Rim.axes e (mollify n T x)) := by
  intro v hv
  have he (u : Pt) : dot (Rim.axes e u) v = dot u (rot e v) := by
    simp only [Rim.axes,dot,cross,rot]
    ring
  rw [he]
  apply H.halfspace
  intro y
  rw [← he]
  exact hw y v hv

theorem BoundedMap.distance (H : BoundedMap T C) (J : BoundedMap U D)
    {b : ℝ} (hb : 0 ≤ b) (hu : ∀ y, √(norm2 (T y - U y)) ≤ b) (n : ℕ) (x : Pt) :
    √(norm2 (mollify n T x - mollify n U x)) ≤ b := by
  let v := mollify n T x - mollify n U x
  have hp : dot v v ≤ b * √(norm2 v) := by
    obtain ⟨hi,he⟩ := H.project n x v
    obtain ⟨hj,hh⟩ := J.project n x v
    have h₁ (p q : Pt) : dot (p-q) v = dot p v - dot q v := by
      simp only [dot,Prod.fst_sub,Prod.snd_sub]
      ring
    calc
      dot v v = ∫ y, (dot (T y) v * kernelAt n x y - dot (U y) v * kernelAt n x y) := by
        rw [integral_sub hi hj,← he,← hh,← h₁]
      _ ≤ ∫ y, (b*√(norm2 v))*kernelAt n x y := by
        apply integral_mono (hi.sub hj) ((kernelAt_test n x).integrable.const_mul _)
        intro y
        change dot (T y) v * kernelAt n x y - dot (U y) v * kernelAt n x y ≤ _
        rw [← sub_mul,← h₁]
        apply mul_le_mul_of_nonneg_right _ (kernelAt_nonneg _ _ _)
        exact ((le_abs_self _).trans (Trace.dot_le _ _)).trans
          (mul_le_mul_of_nonneg_right (hu y) (Real.sqrt_nonneg _))
      _ = _ := by rw [integral_const_mul,kernelAt_integral,mul_one]
  change √(norm2 v) ≤ b
  change norm2 v ≤ b * √(norm2 v) at hp
  by_contra! hn
  nlinarith only [hp,mul_lt_mul_of_pos_right hn (hb.trans_lt hn),
    Real.sq_sqrt (Rim.norm_pos v)]

namespace Raw

theorem family (H : Raw S.c κ F) (hb : B.correct) (hs : S.correct B Real.sqrt) (n : ℕ) :
    Family S.c κ (regularize n F) := by
  refine ⟨H.nonneg,?_,H.regularize_measurable n,?_,?_,?_,?_⟩
  · intro x
    have he : F origin = fun _ => (0:Pt) := funext H.zero
    rw [regularize,he]
    simp [mollify,Push.Chain.avg,mix_eq,origin]
  · intro q hq
    exact ((H.bounded hb hs hq).smooth n).of_le (by simp)
  · intro _ _
    exact ⟨2 * gradientMass n,fun _ hq x _ => (H.bounded hb hs hq).derivative_bound n x⟩
  · exact fun q hq x => (H.bounded hb hs hq).body (H.body q hq) n x
  exact fun p q hp hq x => (H.bounded hb hs hp).distance (H.bounded hb hs hq)
    (mul_nonneg H.nonneg (Real.sqrt_nonneg _)) (H.lip p q hp hq) n x

end Raw

end PlanarLJ.Cap.Calibration
