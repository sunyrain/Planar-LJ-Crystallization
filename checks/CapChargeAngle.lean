import CapChargeBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


namespace Charge
open Real Push.Fan

variable {X : Config ℝ} {M : Mesh} {a b c r : Pt} {s : Sector}

private theorem step (h : leftOf a b c) (hr : a ≠ r) :
    reading a r c / π - reading a r b / π + (if c = r then 2 else 0) ≤ ratio a b c := by
  have hb := leftNeq h
  have hc := (leftNeq (leftCyc (leftCyc h))).symm
  have hi : 0 < (quotient a b c).im := by
    rw [quotient_im]
    exact div_pos h (Complex.normSq_pos.mpr (ray_ne hb))
  have ha : 0 < (quotient a b c).arg :=
    (Complex.arg_nonneg_iff.mpr hi.le).lt_of_ne
      (fun he => hi.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  have he : ratio a b c * π = reading a b c := by
    simp only [ratio_eq hb hc,reading,if_pos ha.le,abs_of_pos ha]
  have hv : ((reading a r b + ratio a b c * π - reading a r c : ℝ) : Real.Angle) = 0 := by
    rw [he,Real.Angle.coe_sub,Real.Angle.coe_add,reading_angle hr hb,
      reading_angle hb hc,reading_angle hr hc]
    abel
  obtain ⟨n,hn⟩ := Real.Angle.coe_eq_zero_iff.mp hv
  rw [zsmul_eq_mul] at hn
  have hl := (reading_bound a r b).1
  have hu := (reading_bound a r c).2
  have hp : 0 < ratio a b c * π := by rw [ratio_eq hb hc,abs_of_pos ha]; exact ha
  by_cases hcr : c = r
  · have hz : reading a r c = 0 := by rw [hcr,reading_self]
    have h₀ : (0:ℝ) < n := by
      apply pos_of_mul_pos_left _ (show (0:ℝ) ≤ 2*π by positivity)
      linarith only [hz,hl,hp,hn]
    have h₁ : (1:ℝ) ≤ n := by
      have h₀' : (0:ℤ) < n := by exact_mod_cast h₀
      exact_mod_cast (show 1 ≤ n by omega)
    rw [if_pos hcr]
    field_simp
    linarith only [hn,mul_le_mul_of_nonneg_right h₁ pi_pos.le]
  have h₀ : (0:ℝ) ≤ n := by
    by_contra! hneg
    have h₀' : n < (0:ℤ) := by exact_mod_cast hneg
    have h₁ : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith only [hn,hl,hp,hu,mul_le_mul_of_nonneg_right h₁ pi_pos.le]
  rw [if_neg hcr,add_zero]
  field_simp
  linarith only [hn,mul_nonneg h₀ pi_pos.le]

private theorem nonzero (h : bond a b) : a ≠ b := by
  rintro rfl
  norm_num [bond,d2,norm2,csub,dot] at h

private theorem measured (hm : M.Valid X) (hp : M.Pointed X) (hs : s ∈ M.sectors)
    (hg : sound s) : s.α = ratio s.x s.y s.z := by
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hs
  cases t with
  | triangle a b c =>
    simp only [Tile.sectors,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> rfl
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp h
    exact (hp _ ht c (hm.fans.sites hs).2.2 hg.1).elim

/-- Angular potential in [-2,0). It is zero on non-bond rays.
At a bonded ray chosen as the cut the full turn restores zero. -/
def level (a r : Pt) (d : Pt × Pt) :=
  if a = d.1 ∧ bond a d.2 then reading a r d.2 / π - 2 else 0

def seam (a r : Pt) (d : Pt × Pt) := if d = (a,r) then (2:ℝ) else 0

theorem local_credit (hm : M.Valid X) (hp : M.Pointed X) (hs : s ∈ M.sectors)
    (hr : bond a r) (h : a = s.x → bond s.x s.y → sound s) :
    level a r s.back - level a r s.out + seam a r s.back ≤ credit a s := by
  by_cases ha : a = s.x
  swap
  · simp [level,seam,Sector.back,Sector.out,credit,Sector.weight,ha,Ne.symm ha]
  subst a
  by_cases hb : bond s.x s.y
  · have hg := h rfl hb
    have hd := step hg.1 (nonzero hr)
    simp only [level,seam,Sector.back,Sector.out,credit,Sector.weight,measured hm hp hs hg,
      if_pos hg,if_pos hb,rev_bond hg.2.2.2,true_and,Prod.mk.injEq,↓reduceIte]
    linarith only [hd]
  have hn : ¬ sound s := fun hg => hb hg.2.1
  simp only [level,seam,Sector.back,Sector.out,credit,if_neg hn,if_neg hb,true_and,
    Prod.mk.injEq,sub_zero]
  by_cases hcr : s.z = r
  · simp [hcr,hr,reading_self]
  rw [if_neg hcr,add_zero]
  split
  · exact sub_nonpos.mpr ((div_le_iff₀ pi_pos).mpr (reading_bound _ _ _).2.le)
  exact le_rfl

end Charge

end PlanarLJ.Cap.Count
