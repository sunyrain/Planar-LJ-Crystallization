import InterpInverse
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

abbrev Twin (ι : Type) := Seq₁ ι × Seq₁ ι

variable {ι : Type}

def side (b : Bool) (x : Twin ι) : Seq₁ ι := if b then x.2 else x.1

def both (f : Bool → Seq₁ ι) : Twin ι := (f false, f true)

theorem side_both (b : Bool) (f : Bool → Seq₁ ι) : side b (both f) = f b := by
  cases b <;> rfl

theorem side_zero (b : Bool) : side b (0 : Twin ι) = 0 := by cases b <;> rfl

theorem side_add (b : Bool) (x y : Twin ι) :
    side b (x+y) = side b x + side b y := by cases b <;> rfl

theorem side_sub (b : Bool) (x y : Twin ι) :
    side b (x-y) = side b x - side b y := by cases b <;> rfl

theorem side_le (b : Bool) (x : Twin ι) : ‖side b x‖ ≤ ‖x‖ := by
  cases b
  · exact norm_fst_le x
  · exact norm_snd_le x

theorem twin_le {x : Twin ι} {C : ℝ} (h : ∀ b, ‖side b x‖ ≤ C) : ‖x‖ ≤ C :=
  max_le (h false) (h true)

theorem twin_ext {x y : Twin ι} (h : ∀ b, side b x = side b y) : x = y :=
  Prod.ext (h false) (h true)

variable [Fintype ι]

/-- Exchange of the two sides is diagonalized by the sum and the difference.
The sign is fixed by M₊ = I + T on the sum. -/
def couple (T : Matrix ι ι ℝ) (x : Twin ι) : Twin ι :=
  (x.1 + mv T x.2, x.2 + mv T x.1)

theorem couple_side (T : Matrix ι ι ℝ) (x : Twin ι) (b : Bool) :
    side b (couple T x) = side b x + mv T (side (!b) x) := by cases b <;> rfl

theorem couple_sub (T : Matrix ι ι ℝ) (x y : Twin ι) :
    couple T (x-y) = couple T x - couple T y := by
  apply twin_ext
  intro b
  simp only [couple_side,side_sub,mv_sub]
  abel

variable [DecidableEq ι]

def splitSolve (T : Matrix ι ι ℝ) (y : Twin ι) : Twin ι :=
  let p := mv (1+T)⁻¹ (y.1+y.2)
  let q := mv (1-T)⁻¹ (y.1-y.2)
  ((1/2:ℝ) • (p+q), (1/2:ℝ) • (p-q))

structure Split (T : Matrix ι ι ℝ) where
  plus : Approx (1+T) 16.16
  minus : Approx (1-T) 3.89

namespace Split
variable {T : Matrix ι ι ℝ} (S : Split T)
include S

theorem solve (y : Twin ι) : couple T (splitSolve T y) = y := by
  let p := mv (1+T)⁻¹ (y.1+y.2)
  let q := mv (1-T)⁻¹ (y.1-y.2)
  have hp : mv (1+T) p = y.1+y.2 := S.plus.right _
  have hq : mv (1-T) q = y.1-y.2 := S.minus.right _
  rw [add_mv,one_mv] at hp
  rw [sub_mv,one_mv] at hq
  have h₁ : mv T p = (y.1+y.2)-p := by rw [← hp]; abel
  have h₂ : mv T q = q-(y.1-y.2) := by rw [← hq]; abel
  change couple T ((1/2:ℝ) • (p+q), (1/2:ℝ) • (p-q)) = y
  apply Prod.ext <;> simp only [couple,mv_smul,mv_sub,mv_add,h₁,h₂] <;> module

theorem lower (x : Twin ι) : ‖x‖ ≤ (16.16+3.89)*‖couple T x‖ := by
  let y := couple T x
  have hp : mv (1+T) (x.1+x.2) = y.1+y.2 := by
    simp only [y,couple,add_mv,one_mv,mv_add]
    abel
  have hq : mv (1-T) (x.1-x.2) = y.1-y.2 := by
    simp only [y,couple,sub_mv,one_mv,mv_sub]
    abel
  have h₁ := S.plus.stable (x.1+x.2)
  have h₂ := S.minus.stable (x.1-x.2)
  rw [hp] at h₁
  rw [hq] at h₂
  have he : ‖x.1+x.2‖ + ‖x.1-x.2‖ ≤ 2*((16.16+3.89)*‖y‖) := by
    linarith only [h₁,h₂,norm_add_le y.1 y.2,norm_sub_le y.1 y.2,norm_fst_le y,norm_snd_le y]
  apply max_le
  · have h := norm_add_le (x.1+x.2) (x.1-x.2)
    rw [show x.1+x.2+(x.1-x.2) = (2:ℝ) • x.1 by module,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at h
    exact (show ‖x.1‖ ≤ _ * ‖y‖ by linarith only [h,he])
  · have h := norm_sub_le (x.1+x.2) (x.1-x.2)
    rw [show x.1+x.2-(x.1-x.2) = (2:ℝ) • x.2 by module,norm_smul,Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)] at h
    exact (show ‖x.2‖ ≤ _ * ‖y‖ by linarith only [h,he])

theorem defect (x y : Twin ι) :
    ‖x - splitSolve T y‖ ≤ (16.16+3.89)*‖couple T x - y‖ := by
  simpa only [couple_sub,S.solve] using S.lower (x - splitSolve T y)

theorem unique {x y : Twin ι} (h : couple T x = y) : x = splitSolve T y := by
  have he := S.defect x y
  rw [h,sub_self,norm_zero,mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem lip (x y : Twin ι) :
    ‖splitSolve T x - splitSolve T y‖ ≤ (16.16+3.89)*‖x-y‖ := by
  simpa only [S.solve] using S.defect (splitSolve T x) y

end Split

end Interpolation

end PlanarLJ.Spectral
