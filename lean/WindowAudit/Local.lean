import WindowAudit.Marked
import WindowAudit.Bridges

/-! Endpoint control is local. No assertion is made about the middle of a long edge. -/
noncomputable section
open Finset Classical
namespace WindowAudit

theorem outside_mark {S : Finset P} {x p : P} {ε H : ℝ}
    (hout : (ε*x.1, ε*x.2) ∉ excluded S ε H) (hp : d2 x p ≤ H^2) : p ∉ S := by
  intro h
  apply hout
  refine Set.mem_iUnion₂.mpr ⟨p,h,?_⟩
  change (ε*x.1 - ε*p.1)^2 + (ε*x.2 - ε*p.2)^2 ≤ (ε*H)^2
  rw [← mul_sub, ← mul_sub, mul_pow,mul_pow,mul_pow,← mul_add]
  exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)

theorem triangle (x y z : P) :
    Real.sqrt (d2 x z) ≤ Real.sqrt (d2 x y) + Real.sqrt (d2 y z) := by
  let f := Complex.measurableEquivRealProd.symm
  have h := dist_triangle (f x) (f y) (f z)
  simp only [dist_eq_norm,Complex.norm_eq_sqrt_sq_add_sq,Complex.sub_re,Complex.sub_im,
    f,Complex.measurableEquivRealProd_symm_apply] at h
  exact h

theorem local_control {B : Finset P} {E : Finset Edge} {δ ε H L : ℝ}
    {x : P} (hl : 1 ≤ L) (hH : L+4 < H)
    (hout : (ε*x.1, ε*x.2) ∉ excluded (marked B E δ) ε H)
    {e : Edge} (hE : e ∈ E) (hi : nearUnit e)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hclose : d2 x (along e t) ≤ (L+1)^2) :
    e.1 ∉ B ∧ e.2 ∉ B ∧ |lengthE e - 1| ≤ δ := by
  have side : d2 e.1 e.2 ≤ (102/100:ℝ)^2 := by
    rw [← lengthE_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hi.2 2
  have hshort (p : P) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
      (h : d2 (along e t) p = a^2 * d2 e.1 e.2) : p ∉ marked B E δ := by
    have h1 : Real.sqrt (d2 (along e t) p) ≤ 102/100 := by
      rw [Real.sqrt_le_iff,h]
      exact ⟨by norm_num,(mul_le_of_le_one_left (d2_nonneg _ _) (by nlinarith)).trans side⟩
    have h2 := Real.sqrt_le_iff.mpr (And.intro (by linarith : 0 ≤ L+1) hclose)
    have hh : Real.sqrt (d2 x p) ≤ H := by linarith [triangle x (along e t) p]
    exact outside_mark hout (Real.sqrt_le_iff.mp hh).2
  have hleft := hshort e.1 t ht.1 ht.2 (by simp only [along,d2];ring)
  have hright := hshort e.2 (1-t) (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
    (by simp only [along,d2];ring)
  refine ⟨fun h => hleft (mem_union_left _ h), fun h => hright (mem_union_left _ h),?_⟩
  by_contra! h
  have hf : e ∈ flagged E δ := mem_filter.mpr ⟨hE,hi,h⟩
  exact hleft (mem_union_right _ (mem_union_left _ (mem_image_of_mem Prod.fst hf)))

end WindowAudit
