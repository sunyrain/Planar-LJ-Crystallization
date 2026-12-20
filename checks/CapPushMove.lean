import CapPushPiece
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

variable {a b c : Pt} {α β γ : ℝ}

def test (Z : Layer) (χ : Cut) (a : Pt) := χ.f (Z.point a)^2

theorem step_dist (Z : Layer) (a b : Pt) :
    dist (Z.point a) (Z.point b) ≤ Z.ε * len a b := by
  have hd := (distance_bounds (Z.point a) (Z.point b)).1
  have he : d2 (Z.point a) (Z.point b) = Z.ε^2 * d2 a b := by
    simp only [Layer.point,d2,csub,scale,norm2,dot]
    ring
  rw [he,← len_sq,← mul_pow] at hd
  exact le_of_sq_le_sq hd (mul_nonneg Z.pos.le (Real.sqrt_nonneg _))

theorem test_lip (χ : Cut) (x y : Pt) :
    |χ.f x^2 - χ.f y^2| ≤ 2*χ.L * dist x y := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (χ.range x).1 (χ.range y).1),mul_assoc]
  exact mul_le_mul (by linarith only [(χ.range x).2,(χ.range y).2]) (χ.lip _ _)
    (abs_nonneg _) (by norm_num)

private theorem move_term (Z : Layer) (χ : Cut) (h : len a b ≤ 5)
    {t r : ℝ} (ht : |t| ≤ 100*r) :
    |t*(test Z χ a-test Z χ b)| ≤ 1000*χ.L*Z.ε*r := by
  have hd := (step_dist Z a b).trans (mul_le_mul_of_nonneg_left h Z.pos.le)
  have hw := (test_lip χ (Z.point a) (Z.point b)).trans
    (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) χ.nonneg))
  rw [abs_mul]
  exact (mul_le_mul ht hw (abs_nonneg _) ((abs_nonneg _).trans ht)).trans_eq (by ring)

namespace Piece

def cost (g : Piece) := g.mass + √g.turns * √g.mass

theorem cost_nonneg {g : Piece} (h : g.Shape) : 0 ≤ g.cost :=
  add_nonneg (mass_nonneg h) (by positivity)

private theorem face_bound (h : (face a b c α β γ).Shape) :
    |corner β (toll a b) (toll b c)| ≤ 100*(face a b c α β γ).cost ∧
    |corner γ (toll b c) (toll c a)| ≤ 100*(face a b c α β γ).cost := by
  obtain ⟨ha,hb,hc,_,_,hs,h₁,h₂⟩ := h
  have he : (face a b c α β γ).turns = 1 := by simp [turns,tally,hs]
  rw [cost,he,Real.sqrt_one,one_mul]
  exact ⟨corner_bound ha hb hc h₁ (face_mass hs),corner_bound hb hc ha h₂ (by
    rw [face_mass hs]
    unfold toll
    ring)⟩

private theorem side_bound (h : (side a b α β).Shape) :
    |corner β (toll a b) Dcost| ≤ 100*(side a b α β).cost := by
  have ht := side_mass (a:=a) (b:=b) h.2.2.2
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity : 0 ≤ √(side a b α β).turns * √(side a b α β).mass))
    (by norm_num : (0:ℝ) ≤ 100))
  rw [Dcost] at ht
  rw [corner,Dcost,abs_le]
  constructor <;> linarith only [ht,h.2.2.1.1,h.2.2.1.2,toll_nonneg a b]

/-- The signed corner costs may be large relative to the face cost,
but their first moment is controlled before any subsequence is taken. -/
theorem move (Z : Layer) (χ : Cut) {g : Piece} (h : g.Shape) :
    |test Z χ g.rep*g.mass - g.raw (test Z χ)| ≤ 2000*χ.L*Z.ε*g.cost := by
  have hp : 0 ≤ 1000*χ.L*Z.ε*g.cost :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) χ.nonneg) Z.pos.le) (cost_nonneg h)
  cases g with
  | face a b c α β γ =>
    obtain ⟨hb,hc⟩ := face_bound h
    have ht := move_term Z χ (show len a b ≤ 5 by linarith only [h.2.2.2.1]) hb
    have hu := move_term Z χ (show len a c ≤ 5 by rw [len_symm]; linarith only [h.2.2.2.2.1]) hc
    rw [rep,face_raw,show (face a b c α β γ).mass =
      corner α (toll a b) (toll c a) + corner β (toll a b) (toll b c) +
      corner γ (toll b c) (toll c a) by rw [mass,face_raw,mul_one,mul_one,mul_one]]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hu).1,
      (abs_le.mp hu).2]
  | side a b α β =>
    have ht := move_term Z χ (show len a b ≤ 5 by linarith only [h.1]) (side_bound h)
    rw [rep,side_raw,show (side a b α β).mass =
      corner α (toll a b) Dcost + corner β (toll a b) Dcost by rw [mass,side_raw,mul_one,mul_one]]
    rw [abs_le]
    constructor <;> linarith only [hp,(abs_le.mp ht).1,(abs_le.mp ht).2]
  | lone a α =>
    rw [show test Z χ (lone a α).rep*(lone a α).mass - (lone a α).raw (test Z χ) = 0 by
      simp only [rep,mass,raw,tally]; ring,abs_zero]
    linarith only [hp]
  | hull a b c α =>
    rw [show test Z χ (hull a b c α).rep*(hull a b c α).mass -
      (hull a b c α).raw (test Z χ) = 0 by simp only [rep,mass,raw,tally]; ring,abs_zero]
    linarith only [hp]

end Piece
end PlanarLJ.Cap.Push
