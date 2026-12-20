import CapWindowPath
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {B : Bulk ℝ} {X : Config ℝ} {e a b q u : Pt} {m : ℕ}

theorem axes_len (he : unit e) (x y : Pt) : len (axes e x) (axes e y) = len x y := by
  rw [len,axes_d2 he]
  rfl

theorem round_grid (hb : B.correct) (x τ : Pt) :
    ∃ q, Lattice B.b (csub q τ) ∧ len x q ≤ 7/10 := by
  let j := round ((x.2-τ.2)/B.b)
  let i := round (x.1-τ.1-(j:ℝ)/2)
  let q := plusP τ (latticePoint B.b (i:ℝ) (j:ℝ))
  have hj : |(x.2-τ.2)/B.b - (j:ℝ)| ≤ 1/2 := abs_sub_round _
  have hi : |x.1-τ.1-(j:ℝ)/2 - (i:ℝ)| ≤ 1/2 := abs_sub_round _
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hj 2) (sq_nonneg B.b)
  rw [sq_abs] at h₁
  rw [sq_abs,← mul_pow,mul_sub,mul_div_cancel₀ _ hb.1.ne'] at h₂
  refine ⟨q,⟨i,j,?_⟩,?_⟩
  · ext <;> simp [q,csub,plusP,intR_real]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [len_sq]
  simp only [d2,norm2,csub,dot,q,plusP,latticePoint]
  linarith only [h₁,h₂,hb.2.1]

private theorem index_size (hb : B.correct) {i j : ℤ}
    (h : csub q a = latticePoint B.b (i:ℝ) (j:ℝ)) :
    ((i.natAbs + j.natAbs : ℕ):ℝ) ≤ 2*len q a := by
  have he : d2 q a = (i:ℝ)^2+i*(j:ℝ)+(j:ℝ)^2 := by
    rw [d2,h]
    simp only [latticePoint,norm2,dot]
    linear_combination ((j:ℝ)^2/4)*hb.2.1
  have hv : 0 ≤ len q a := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,len_sq,he,Nat.cast_add,Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs]
  have hs := sq_nonneg (|(i:ℝ)|-|(j:ℝ)|)
  rw [sub_sq,sq_abs,sq_abs] at hs
  rw [add_sq,sq_abs,sq_abs]
  linarith only [hs,sq_nonneg ((i:ℝ)+j)]

private theorem index_coord (B : Bulk ℝ) (i j : ℤ) :
    Push.asComplex (latticePoint B.b (i:ℝ) (j:ℝ)) = index B i j := by
  apply Complex.ext <;> simp [index,latticePoint,root6,Push.asComplex] <;> ring

theorem grid_target (hb : B.correct) (hl : Lattice B.b (csub q (axes e a))) :
    ∃ i j : ℤ, ((i.natAbs + j.natAbs : ℕ):ℝ) ≤ 2*len q (axes e a) ∧
      ∀ b, ‖dir e a b - index B i j‖ = len (axes e b) q := by
  obtain ⟨i,j,hi⟩ := hl
  rw [intR_real,intR_real] at hi
  refine ⟨i,j,index_size hb hi,fun b => ?_⟩
  have h : Push.asComplex (csub q (axes e a)) = Push.asComplex q - coord e a := rfl
  rw [← index_coord,← hi,h,dir,sub_sub_sub_cancel_right,← dist_eq_norm,coord,dist_complex]

/-- Radius of the complete-star neighbourhood, including the
additional lattice layer used for the reverse match. -/
def radius (m : ℕ) := 3 + 4*(8*pitch m + 4)
def precision (m : ℕ) := 1/(thickness m)^2
def tolerance (m : ℕ) := precision m / (radius m*(4+15*radius m))

theorem radius_bound (m : ℕ) : 8*pitch m + 3 ≤ radius m := by
  unfold radius
  linarith only [pitch_pos m]

theorem radius_pos (m : ℕ) : 0 < radius m := by
  linarith only [radius_bound m,pitch_pos m]

theorem precision_pos (m : ℕ) : 0 < precision m :=
  div_pos zero_lt_one (pow_pos (thick_pos _) _)

theorem precision_bound (m : ℕ) : precision m ≤ 1/10 := by
  rw [precision,div_le_div_iff₀ (pow_pos (thick_pos _) _) (by norm_num)]
  nlinarith only [thick_lower m,Nat.cast_nonneg (α:=ℝ) m]

theorem tolerance_pos (m : ℕ) : 0 < tolerance m := by
  have h := radius_pos m
  exact div_pos (precision_pos m) (by positivity)

end PlanarLJ.Cap.Window
