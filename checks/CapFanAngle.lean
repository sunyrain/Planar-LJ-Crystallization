import CapPushMesh
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push
open Real Classical

/-- A sector sweeps either the vacant interior of a triangle at its
vertex, or the exterior at a hull vertex. Repeated endpoint rays
represent a complete turn only when there is a single neighbour. -/
def Clear (X : Config ℝ) (E : Pt → Pt → Prop) (s : Sector) : Prop :=
  (leftOf s.x s.y s.z ∧ s.α = ratio s.x s.y s.z ∧
    ∀ d ∈ X, E s.x d → ¬(leftOf s.x s.y d ∧ leftOf s.x d s.z)) ∨
  (s.α = 2-ratio s.x s.y s.z ∧ (∀ d ∈ X, ¬leftOf s.x s.y d ∧ ¬leftOf s.x d s.z) ∧
    (s.y = s.z → ∀ d ∈ X, E s.x d → d = s.y))

namespace Fan

variable {a b c r : Pt}

def ray (a b : Pt) := asComplex b - asComplex a
def quotient (a b c : Pt) := ray a c / ray a b

theorem ray_ne (h : a ≠ b) : ray a b ≠ 0 := by
  refine sub_ne_zero.mpr (fun he => h ?_)
  exact Prod.ext (congrArg Complex.re he.symm) (congrArg Complex.im he.symm)

theorem quotient_im (a b c : Pt) :
    (quotient a b c).im = turn a b c / Complex.normSq (ray a b) := by
  rw [quotient,Complex.div_im]
  simp only [ray,asComplex,Complex.sub_im,Complex.sub_re,turn,cross,csub]
  ring

theorem quotient_re (a b c : Pt) :
    (quotient a b c).re = dot (csub b a) (csub c a) / Complex.normSq (ray a b) := by
  rw [quotient,Complex.div_re]
  simp only [ray,asComplex,Complex.sub_im,Complex.sub_re,dot,csub]
  ring

private theorem angle_arg {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle u v = |(u/v).arg| := by
  apply arccos_eq_of_eq_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)
  rw [cos_abs,Complex.cos_arg (div_ne_zero hu hv)]
  simp [div_eq_mul_inv,Complex.normSq_eq_norm_sq]
  field_simp

theorem ratio_eq (hb : a ≠ b) (hc : a ≠ c) :
    ratio a b c * π = |(quotient a b c).arg| := by
  rw [ratio,div_mul_cancel₀ _ pi_pos.ne']
  exact angle_arg (ray_ne hc) (ray_ne hb)

/-- Reading in radians on the half-open interval cut at the ray ab. -/
def reading (a b c : Pt) :=
  let t := (quotient a b c).arg
  if 0 ≤ t then t else t + 2*π

theorem reading_bound (a b c : Pt) : 0 ≤ reading a b c ∧ reading a b c < 2*π := by
  have hi := Complex.arg_mem_Ioc (quotient a b c)
  simp only [reading]
  split <;> constructor <;> linarith [hi.1,hi.2,pi_pos]

theorem reading_self (a b : Pt) : reading a b b = 0 := by
  simp [reading,quotient]

theorem reading_angle (hb : a ≠ b) (hc : a ≠ c) :
    (reading a b c : Real.Angle) =
      ((ray a c).arg : Real.Angle) - ((ray a b).arg : Real.Angle) := by
  rw [← Complex.arg_div_coe_angle (ray_ne hc) (ray_ne hb)]
  simp only [reading,quotient]
  split
  · rfl
  rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]

theorem turn_rev (a b c : Pt) : turn a c b = -turn a b c := by
  unfold turn cross csub
  ring

theorem reading_small (hb : a ≠ b) (ht : ¬leftOf a c b) : reading a b c ≤ π := by
  have ha : 0 ≤ (quotient a b c).arg := by
    rw [Complex.arg_nonneg_iff,quotient_im]
    exact div_nonneg (by rw [← neg_nonpos,← turn_rev]; exact le_of_not_gt ht)
      (Complex.normSq_pos.mpr (ray_ne hb)).le
  simpa only [reading,if_pos ha] using Complex.arg_le_pi (quotient a b c)

theorem reading_large (hb : a ≠ b) (hc : a ≠ c) (ht : ¬leftOf a b c)
    (hr : turn a b c = 0 → 0 < dot (csub b a) (csub c a) → False) :
    π ≤ reading a b c := by
  have hi : (quotient a b c).im ≤ 0 := by
    rw [quotient_im]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht)
      (Complex.normSq_pos.mpr (ray_ne hb)).le
  rcases hi.lt_or_eq with h|h
  · have ht' := Complex.arg_neg_iff.mpr h
    simp only [reading,if_neg ht'.not_ge]
    linarith only [Complex.neg_pi_lt_arg (quotient a b c)]
  have hv : (quotient a b c).re < 0 := by
    by_contra! h'
    have hh : 0 < (quotient a b c).re := h'.lt_of_ne fun hr' =>
      div_ne_zero (ray_ne hc) (ray_ne hb) (Complex.ext hr'.symm h)
    rw [quotient_re] at hh
    rw [quotient_im] at h
    have hp := Complex.normSq_pos.mpr (ray_ne hb)
    exact hr ((div_eq_zero_iff.mp h).resolve_right hp.ne') ((div_pos_iff_of_pos_right hp).mp hh)
  simp only [reading,Complex.arg_eq_pi_iff.mpr ⟨hv,h⟩,if_pos pi_pos.le,le_refl]

end Fan

end PlanarLJ.Cap.Push
