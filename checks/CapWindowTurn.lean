import CapWindowStar
import CapRimLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {X : Config ℝ} {B : Bulk ℝ} {a b c e : Pt} {δ : ℝ}

/-- The positive elementary rotation of the triangular lattice. -/
def root6 (B : Bulk ℝ) : ℂ := ⟨1/2,B.b⟩

theorem root6_norm (hb : B.correct) : ‖root6 B‖ = 1 := by
  have h : ‖root6 B‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [root6]
    linarith only [hb.2.1]
  nlinarith only [h,norm_nonneg (root6 B)]

theorem root6_quad (hb : B.correct) : (root6 B)^2 = root6 B - 1 := by
  apply Complex.ext <;> simp only [root6,sq,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im] <;> linarith only [hb.2.1]

theorem root6_cube (hb : B.correct) : (root6 B)^3 = -1 := by
  linear_combination (root6 B+1)*root6_quad hb

theorem root6_pow (hb : B.correct) : (root6 B)^6 = 1 := by
  rw [show (6:ℕ) = 3*2 from rfl,pow_mul,root6_cube hb]
  norm_num

def coord (e a : Pt) := Push.asComplex (axes e a)

def dir (e a b : Pt) := coord e b - coord e a

theorem coord_eq (e a : Pt) : coord e a = conj (Push.asComplex e) * Push.asComplex a := by
  apply Complex.ext <;>
    simp only [coord,axes,dot,cross,Push.asComplex,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im] <;> ring

theorem dir_eq (e a b : Pt) : dir e a b = conj (Push.asComplex e) * Push.vec a b := by
  rw [dir,coord_eq,coord_eq,Push.vec,mul_sub]

theorem asComplex_norm (he : unit e) : ‖Push.asComplex e‖ = 1 := by
  have h : ‖Push.asComplex e‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; exact he
  nlinarith only [h,norm_nonneg (Push.asComplex e)]

theorem dir_norm (he : unit e) (a b : Pt) : ‖dir e a b‖ = len a b := by
  rw [dir_eq,norm_mul,Complex.norm_conj,asComplex_norm he,one_mul,len_complex]
  rfl

theorem dev_cost (h : bond a b) :
    (d2 a b - 1)^2 ≤ 5*penal Real.sqrt (d2 a b) := by
  have hd := bond_dev h
  rw [Flux.dev,← len_complex,len_sq] at hd
  exact hd

private theorem spin_norm (hb : B.correct) (a b c : Pt) :
    ‖Push.vec a c - root6 B * Push.vec a b‖^2 =
      (d2 a b + d2 b c + d2 c a)/2 - 2*B.b*turn a b c := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  have h := hb.2.1
  simp only [Push.vec,Push.asComplex,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,root6,d2,norm2,dot,turn,cross,csub]
  linear_combination (((b.1-a.1)^2+(b.2-a.2)^2)/4)*h

/-- The forward and backward rotation errors multiply to the variance
of the three squared lengths. Counterclockwise orientation keeps the
second factor away from zero. -/
private theorem spin_variance (hb : B.correct) (a b c : Pt) :
    ‖Push.vec a c - root6 B * Push.vec a b‖^2 *
      ((d2 a b + d2 b c + d2 c a)/2 + 2*B.b*turn a b c) =
      (3*((d2 a b-1)^2+(d2 b c-1)^2+(d2 c a-1)^2) -
        (d2 a b+d2 b c+d2 c a-3)^2)/2 := by
  have hh : 4*turn a b c^2 =
      4*d2 a b*d2 c a - (d2 a b+d2 c a-d2 b c)^2 := by
    simp only [turn,cross,d2,norm2,dot,csub]
    ring
  rw [spin_norm hb]
  linear_combination -(turn a b c)^2*hb.2.1 - 3/4*hh

theorem spin_bound (hb : B.correct) (he : unit e) (hg : GoodTriple X a b c)
    (hd : 0 ≤ δ) (hm : strain (a,b,c) ≤ δ^2) :
    ‖dir e a c - root6 B * dir e a b‖ ≤ 3*δ := by
  rw [dir_eq,dir_eq,mul_left_comm (root6 B),← mul_sub,norm_mul,Complex.norm_conj,
    asComplex_norm he,one_mul]
  obtain ⟨_,_,_,ht,h₁,h₂,h₃⟩ := hg
  have hp : 1 ≤ (d2 a b + d2 b c + d2 c a)/2 + 2*B.b*turn a b c := by
    linarith only [h₁.1,h₂.1,h₃.1,mul_pos hb.1 (show 0 < turn a b c from ht)]
  apply le_of_sq_le_sq _ (by positivity)
  apply (le_mul_of_one_le_right (sq_nonneg _) hp).trans
  rw [spin_variance hb]
  unfold strain at hm
  linarith only [dev_cost h₁,dev_cost h₂,dev_cost h₃,hm,
    sq_nonneg (d2 a b+d2 b c+d2 c a-3),sq_nonneg δ]

end PlanarLJ.Cap.Window
