import CapTraceFrame
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

variable {n p x : Pt}

def supportValue (c : Pt → ℝ) (n : Pt) :=
  sSup ((fun x => dot x n) '' {x | wulff c x})

theorem dot_le (a b : Pt) :
    |dot a b| ≤ Real.sqrt (norm2 a)*Real.sqrt (norm2 b) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Rim.norm_pos a),Real.sq_sqrt (Rim.norm_pos b)]
  have he : norm2 a*norm2 b - dot a b^2 = cross a b^2 := by
    unfold norm2 dot cross
    ring
  linarith only [he,sq_nonneg (cross a b)]

theorem unit_inner (hi : InteriorBound c) (hn : unit n) :
    ∃ t : ℝ, 0 < t ∧ wulff c (scale t n) ∧ dot (scale t n) n = t := by
  obtain ⟨t,ht,hv⟩ := hi
  have he (p : Pt) : dot (scale t n) p = t*dot n p := by unfold scale dot; ring
  refine ⟨t,ht,fun p hp => ?_,by rw [he,show dot n n = 1 from hn,mul_one]⟩
  have hh := (le_abs_self _).trans (dot_le n p)
  rw [show norm2 n = 1 from hn,show norm2 p = 1 from hp,Real.sqrt_one,one_mul] at hh
  rw [he]
  linarith only [ht,hv p hp,mul_le_mul_of_nonneg_left hh ht.le]

theorem body_nonempty (hi : InteriorBound c) : ∃ x, wulff c x := by
  obtain ⟨t,_,hw,_⟩ := unit_inner hi (n := (1,0)) (by norm_num [unit,norm2,dot])
  exact ⟨_,hw⟩

theorem support_attained (hi : InteriorBound c) (n : Pt) :
    ∃ x, wulff c x ∧ dot x n = supportValue c n ∧ ∀ y, wulff c y → dot y n ≤ dot x n := by
  let f := fun x => dot x n
  have hf : Continuous f := by unfold f dot; fun_prop
  obtain ⟨x,hx,hh⟩ := (compact_wulff c).exists_isMaxOn (body_nonempty hi) hf.continuousOn
  have hv : IsGreatest (f '' {x | wulff c x}) (f x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hh hy⟩
  exact ⟨x,hx,hv.csSup_eq.symm,fun _ hy => hh hy⟩

theorem support_lower (hi : InteriorBound c) (hx : wulff c x) (n : Pt) :
    dot x n ≤ supportValue c n := by
  obtain ⟨_,_,he,hh⟩ := support_attained hi n
  exact (hh x hx).trans_eq he

theorem support_bounds (hi : InteriorBound c) (hn : unit n) :
    0 < supportValue c n ∧ supportValue c n ≤ c n := by
  obtain ⟨t,ht,hw,he⟩ := unit_inner hi hn
  obtain ⟨x,hx,hh,_⟩ := support_attained hi n
  exact ⟨ht.trans_le (he.symm.le.trans (support_lower hi hw n)),hh.symm.le.trans (hx _ hn)⟩

theorem support_upper (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) (hn : unit n) : supportValue c n < 7179/5000 := by
  obtain ⟨x,hx,he,_⟩ := support_attained hi n
  have hh := (le_abs_self _).trans (dot_le x n)
  rw [show norm2 n = 1 from hn,Real.sqrt_one,mul_one,he] at hh
  exact hh.trans_lt (wulff_cap hb hc hx)

private theorem support_diff (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) (n p : Pt) :
    supportValue c n - supportValue c p ≤ 3*dist n p := by
  obtain ⟨x,hx,he,_⟩ := support_attained hi n
  have hd : √(norm2 (csub n p)) ≤ 2*dist n p := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,(distance_bounds n p).2.trans
      (by nlinarith only [sq_nonneg (dist n p)])⟩
  have hh := (le_abs_self _).trans (dot_le x (csub n p))
  rw [show dot x (csub n p) = dot x n-dot x p by unfold dot csub; ring,he] at hh
  have hv := mul_le_mul (wulff_cap hb hc hx).le hd (by positivity) (by norm_num)
  linarith only [hh,hv,dist_nonneg (x:=n) (y:=p),support_lower hi hx p]

theorem support_continuous (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) : Continuous (supportValue c) := by
  have h : LipschitzWith 3 (supportValue c) := by
    apply LipschitzWith.of_dist_le_mul
    intro n p
    rw [Real.dist_eq]
    have hh := support_diff hb hc hi p n
    rw [dist_comm] at hh
    norm_num
    exact abs_sub_le_iff.mpr ⟨support_diff hb hc hi n p,hh⟩
  exact h.continuous

end Trace

end PlanarLJ.Cap
