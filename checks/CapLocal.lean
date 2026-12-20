import CapDecay
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ}
/-- The positions after the finite separation procedure. The factor ε
is still the original one when a site has been removed. -/
structure Layer where
  X : Config ℝ
  sep : PlanarLJ.Analysis.Sep (1/2) X
  ε : ℝ
  pos : 0 < ε
  p : Pt

/-- Scalar cutoffs in macroscopic coordinates. -/
structure Cut where
  f : Pt → ℝ
  L : ℝ
  nonneg : 0 ≤ L
  range : ∀ x, f x ∈ Set.Icc (0:ℝ) 1
  lip : ∀ x y, |f x - f y| ≤ L * dist x y

namespace Layer
variable (Y : Layer) (J : KernelData B)

def point (x : Pt) := csub (scale Y.ε x) Y.p

def testEnergy (B : Bulk ℝ) (w : Pt → ℝ) :=
  Y.ε * vsum Y.X fun x => w (Y.point x) * (vsum Y.X (pair B x)/2 - eStar B)

def row (χ : Cut) :=
  Y.ε/2 * weightedRow Y.X J.kernel (fun x => χ.f (Y.point x))

/-- The non-kernel part of the signed local energy. It need not be
nonnegative pointwise. -/
def rest (χ : Cut) :=
  Y.testEnergy B (fun z => (χ.f z)^2) - Y.row J χ

theorem split_energy (χ : Cut) :
    Y.testEnergy B (fun z => 1-(χ.f z)^2) + Y.rest J χ + Y.row J χ =
      Y.ε * delta B Y.X := by
  let v := fun x => vsum Y.X (pair B x)/2 - eStar B
  have he : vsum Y.X v = delta B Y.X := by
    unfold v
    simp only [div_eq_mul_inv,mul_comm (vsum _ _) ((2:ℝ)⁻¹)]
    rw [sumSub,sumConst,sum_mul,delta,energy]
    ring
  unfold rest testEnergy
  rw [← he]
  have h (x : Pt) : (1-χ.f (Y.point x)^2)*v x = v x - χ.f (Y.point x)^2*v x := by ring
  change Y.ε * vsum Y.X (fun x => (1-χ.f (Y.point x)^2)*v x) +
    (Y.ε * vsum Y.X (fun x => χ.f (Y.point x)^2*v x) - Y.row J χ) +
    Y.row J χ = Y.ε * vsum Y.X v
  simp_rw [h]
  rw [sumSub]
  ring

private theorem cut_distance (χ : Cut) (x y : Pt) :
    (χ.f (Y.point x)-χ.f (Y.point y))^2 ≤ (χ.L*Y.ε)^2 * d2 x y := by
  have hd := (distance_bounds (Y.point x) (Y.point y)).1
  have hxy : d2 (Y.point x) (Y.point y) = Y.ε^2 * d2 x y := by
    simp only [point,csub,scale,d2,norm2,dot]
    ring
  have h := pow_le_pow_left₀ (abs_nonneg _) (χ.lip (Y.point x) (Y.point y)) 2
  rw [sq_abs,mul_pow] at h
  rw [hxy] at hd
  rw [mul_pow,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

/-- Quantitative version of (11). A constant-vector kernel bound
alone would not suffice for this step. -/
theorem row_floor (hb : B.correct) (χ : Cut) :
    -(192 * J.decay * χ.L^2 * (Y.ε^2 * Y.X.length) * Y.ε) ≤ Y.row J χ := by
  let f := fun x => χ.f (Y.point x)
  let M := (χ.L*Y.ε)^2
  have hh (x) (hx : x ∈ Y.X) :
      -(M*(768*J.decay)) ≤ vsum Y.X (fun y => J.kernel x y * (f x - f y)^2) := by
    have h := kernel_moment J x Y.sep hx
    have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (χ.L*Y.ε))
    have h₂ := sumCompare Y.X (fun y => (-M) * (|J.kernel x y| * d2 x y))
      (fun y => J.kernel x y * (f x - f y)^2) (by
        intro y _
        have h₃ := mul_le_mul_of_nonneg_left (Y.cut_distance χ x y) (abs_nonneg (J.kernel x y))
        have h₄ := mul_le_mul_of_nonneg_right (neg_abs_le (J.kernel x y)) (sq_nonneg (f x - f y))
        unfold M f at *
        linarith only [h₃,h₄])
    rw [sum_mul] at h₂
    unfold M at *
    linarith only [h₁,h₂]
  have hsum := sumCompare Y.X (fun _ => -(M*(768*J.decay)))
    (fun x => vsum Y.X (fun y => J.kernel x y * (f x - f y)^2)) hh
  rw [sumConst,natR_real] at hsum
  have heq := polarization Y.X J.kernel f (by
    intro x y
    rw [KernelData.kernel,KernelData.kernel,distSymm])
  change _ ≤ remainder Y.X J.kernel f at hsum
  have hlow : (Y.X.length:ℝ) * -(M*(768*J.decay)) ≤ 2 * weightedRow Y.X J.kernel f := by
    linarith only [hsum,heq,J.positive hb Y.X f]
  change _ ≤ Y.ε / 2 * weightedRow Y.X J.kernel f
  unfold M at hlow
  linarith only [mul_le_mul_of_nonneg_left hlow Y.pos.le]

end Layer
end PlanarLJ.Cap
