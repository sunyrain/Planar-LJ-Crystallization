import CapPushAngle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

def len (a b : Pt) := Real.sqrt (d2 a b)

def toll (a b : Pt) := Flux.score (len a b)

theorem len_symm (a b : Pt) : len a b = len b a := by rw [len,len,distSymm]

theorem len_sq (a b : Pt) : len a b ^ 2 = d2 a b :=
  Real.sq_sqrt ((sq_nonneg _).trans (distance_bounds a b).1)

theorem toll_symm (a b : Pt) : toll a b = toll b a := by rw [toll,toll,len_symm]

theorem toll_nonneg (a b : Pt) : 0 ≤ toll a b := Flux.score_nonneg _

theorem toll_adjust (a b : Pt) : correction (d2 a b) = toll a b - Dcost := by
  have h : 0 ≤ len a b := Real.sqrt_nonneg _
  have ht : d2 a b < (131/100:ℝ)^2 ↔ len a b < 131/100 := by
    rw [← len_sq]
    constructor <;> intro hh <;> nlinarith
  have hs : d2 a b < (93/100:ℝ)^2 ↔ len a b < 93/100 := by
    rw [← len_sq]
    constructor <;> intro hh <;> nlinarith
  rw [correction,toll,Flux.score,if_congr ht rfl rfl]
  split
  · rw [if_congr hs rfl rfl,penal,show d2 a b^4 = len a b^8 by
      rw [← len_sq,← pow_mul]]
    rfl
  rw [sub_self]

/-- Connected components inside a triangle, plus the exterior sector
at each hull site. The first vertex is used as the representative.
The directed side of a two-vertex component follows its triangle. -/
inductive Piece where
  | face (a b c : Pt) (α β γ : ℝ)
  | side (a b : Pt) (α β : ℝ)
  | lone (a : Pt) (α : ℝ)
  | hull (a b c : Pt) (α : ℝ)

namespace Piece

def rep : Piece → Pt
  | face a _ _ _ _ _ | side a _ _ _ | lone a _ | hull a _ _ _ => a

/-- Angle and directed incidence counts. Missing long sides need no
record since their correction is zero. -/
def tally (d : Pt → ℝ) (k : Pt → Pt → ℝ) : Piece → ℝ
  | face a b c α β γ =>
    α*d a + β*d b + γ*d c + k a b + k b a + k b c + k c b + k c a + k a c
  | side a b α β => α*d a + β*d b + k a b + k b a
  | lone a α => α*d a
  | hull a b c α => α*d a + k a b + k a c

def turns (g : Piece) := g.tally (fun _ => 1) (fun _ _ => 0)

def raw (f : Pt → ℝ) (g : Piece) :=
  g.tally (fun a => 3*Dcost/2*f a) (fun a b => correction (d2 a b)/4*f a)

def mass (g : Piece) := g.raw (fun _ => 1)

def current (f : Pt → Pt → ℂ) : Piece → ℂ
  | face a b c _ _ _ => f a b + f b c + f c a
  | side a b _ _ => f a b
  | lone _ _ => 0
  | hull a b c _ => ((2:ℂ)⁻¹) * (f a b + f c a)

/-- Only the two corners that move need the cosine rule. In the
one-edge case the missing angle is at most π/3. -/
def Shape : Piece → Prop
  | face a b c α β γ =>
    0 < len a b ∧ 0 < len b c ∧ 0 < len c a ∧
    len a b ≤ 42/10 ∧ len c a ≤ 42/10 ∧ α+β+γ = 1 ∧
    Angle (len a b) (len b c) (len c a) β ∧ Angle (len b c) (len c a) (len a b) γ
  | side a b α β => len a b ≤ 21/10 ∧ α ∈ Set.Icc (0:ℝ) 1 ∧ β ∈ Set.Icc (0:ℝ) 1 ∧
    2/3 ≤ α+β
  | lone _ α => 0 ≤ α
  | hull _ _ _ α => 1 ≤ α

/-- Edge inequalities in the original unscaled units. -/
def Price (f : Pt → Pt → ℂ) : Piece → Prop
  | face a b c _ _ _ => ‖f a b + f b c + f c a‖ ≤ 26/9*(toll a b+toll b c+toll c a)
  | side a b _ _ => ‖f a b‖ ≤ 26/9*(Dcost+toll a b)
  | lone _ _ => True
  | hull a b c _ => ‖f a b‖ ≤ 26/9*(Dcost+toll a b) ∧ ‖f c a‖ ≤ 26/9*(Dcost+toll c a)

variable {a b c : Pt} {α β γ : ℝ} {g : Piece} {j : Pt → Pt → ℂ}

theorem face_raw (f : Pt → ℝ) :
    (face a b c α β γ).raw f =
      corner α (toll a b) (toll c a)*f a + corner β (toll a b) (toll b c)*f b +
      corner γ (toll b c) (toll c a)*f c := by
  simp only [raw,tally,toll_adjust,toll_symm b a,toll_symm c b,toll_symm a c,corner]
  ring

theorem face_mass (h : α+β+γ = 1) :
    (face a b c α β γ).mass = (toll a b+toll b c+toll c a)/2 := by
  rw [mass,face_raw,corner,corner,corner]
  linear_combination (3*Dcost/2)*h

theorem side_raw (f : Pt → ℝ) :
    (side a b α β).raw f = corner α (toll a b) Dcost*f a + corner β (toll a b) Dcost*f b := by
  simp only [raw,tally,toll_adjust,toll_symm b a,corner]
  ring

theorem side_mass (h : 2/3 ≤ α+β) :
    (Dcost+toll a b)/2 ≤ (side a b α β).mass := by
  rw [mass,side_raw,corner,corner,Dcost]
  linarith only [h]

theorem hull_mass (h : 1 ≤ α) :
    Dcost+(toll a b+toll c a)/4 ≤ (hull a b c α).mass := by
  simp only [mass,raw,tally,toll_adjust,toll_symm a c,Dcost]
  linarith only [h]

theorem turns_nonneg (h : g.Shape) : 0 ≤ g.turns := by
  cases g with
  | face a b c α β γ =>
    simp only [turns,tally,mul_one,add_zero,h.2.2.2.2.2.1,zero_le_one]
  | side a b α β =>
    simp only [turns,tally,mul_one,add_zero]
    exact add_nonneg h.2.1.1 h.2.2.1.1
  | lone a α => simpa only [turns,tally,mul_one] using h
  | hull a b c α => simpa only [turns,tally,mul_one,add_zero] using zero_le_one.trans h

theorem mass_nonneg (h : g.Shape) : 0 ≤ g.mass := by
  cases g with
  | face a b c α β γ =>
    rw [face_mass h.2.2.2.2.2.1]
    exact div_nonneg (add_nonneg (add_nonneg (toll_nonneg _ _) (toll_nonneg _ _))
      (toll_nonneg _ _)) (by norm_num)
  | side a b α β => exact le_trans (div_nonneg (add_nonneg (by norm_num [Dcost])
      (toll_nonneg a b)) (by norm_num)) (side_mass h.2.2.2)
  | lone a α =>
    simp only [mass,raw,tally,mul_one]
    exact mul_nonneg h (by norm_num [Dcost])
  | hull a b c α => exact le_trans (add_nonneg (by norm_num [Dcost]) (div_nonneg
      (add_nonneg (toll_nonneg a b) (toll_nonneg c a)) (by norm_num))) (hull_mass h)

theorem current_le (h : g.Shape) (hp : g.Price j) :
    ‖g.current j‖ ≤ 52/9*g.mass := by
  cases g with
  | face a b c α β γ =>
    rw [current,face_mass h.2.2.2.2.2.1]
    unfold Price at hp
    linarith only [hp]
  | side a b α β =>
    rw [current]
    unfold Price at hp
    linarith only [hp,side_mass (a:=a) (b:=b) h.2.2.2]
  | lone a α =>
    rw [current,norm_zero]
    exact mul_nonneg (by norm_num) (mass_nonneg h)
  | hull a b c α =>
    rw [current,norm_mul,norm_inv,Complex.norm_two]
    linarith only [hp.1,hp.2,norm_add_le (j a b) (j c a),
      hull_mass (a:=a) (b:=b) (c:=c) h,show (0:ℝ) ≤ Dcost by norm_num [Dcost]]

end Piece
end PlanarLJ.Cap.Push
