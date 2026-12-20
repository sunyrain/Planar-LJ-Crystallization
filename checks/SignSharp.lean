import SignDense
import SignFinal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {s : ℝ}

theorem zero_set (hb : B.correct) (b : Bool)
    (hs : (if b then 0 else (131/100:ℝ)^2) ≤ s) :
    gapNorm B (exactKernel hb) b false s = 0 ↔ Node s :=
  let h := actual_law hb
  let hp := actual_tracks hb
  zeros_closed h hp (signs hb) (compact_strict h hp) b s hs

theorem spectral_zeros (hb : B.correct) (hs : 0 ≤ s) :
    (exactKernel hb).V B s = 0 ↔ Node s := by
  simpa only [gapNorm,weightedDual,if_true,Bool.false_eq_true,if_false,sub_zero,
    div_eq_zero_iff,mul_eq_zero,(unit_pos hb).ne',(Real.exp_pos _).ne',or_false,false_or]
    using zero_set hb true hs

theorem outer_contacts (hb : B.correct) (hs : (131/100:ℝ)^2 ≤ s) :
    (exactKernel hb).H B s = lj (alpha B) s ↔ Node s := by
  simpa only [gapNorm,direct,if_true,Bool.false_eq_true,if_false,sub_zero,zero_add,
    div_eq_zero_iff,mul_eq_zero,(unit_pos hb).ne',(Real.exp_pos _).ne',or_false,
    false_or,sub_eq_zero,eq_comm (a := lj (alpha B) s)] using zero_set hb false hs

/-- The mask imposes more zeros than the lattice shells alone. -/
theorem additional_contact (hb : B.correct) :
    (exactKernel hb).V B 40 = 0 ∧
    (exactKernel hb).H B 40 = lj (alpha B) 40 ∧
    ∀ x : Pt, Lattice B.b x → norm2 x ≠ 40 := by
  have hn : Node 40 := ⟨40,by norm_num,by decide⟩
  refine ⟨(spectral_zeros hb (by norm_num)).mpr hn,(outer_contacts hb (by norm_num)).mpr hn,?_⟩
  rintro _ ⟨i,j,rfl⟩ he
  rw [triMetric hb.2.1,intR_real,intR_real] at he
  have hm : i^2+i*j+j^2 = 40 := by
    rw [sq,sq]
    exact_mod_cast he
  let a : Fin 16 := ⟨(i%16).toNat,by omega⟩
  let c : Fin 16 := ⟨(j%16).toNat,by omega⟩
  have ha : (a.val:ℤ) = i%16 := by dsimp [a]; omega
  have hc : (c.val:ℤ) = j%16 := by dsimp [c]; omega
  have h := (show ∀ u v : Fin 16, ((u.val:ℤ)^2+u.val*v.val+(v.val:ℤ)^2) % 16 ≠ 8
    by decide +kernel) a c
  rw [ha,hc] at h
  apply h
  rw [show ((i%16)^2+(i%16)*(j%16)+(j%16)^2) % 16 = (i^2+i*j+j^2) % 16 by
    simp only [pow_two,Int.add_emod,Int.mul_emod,Int.emod_emod],hm]
  decide

theorem strict_short (hb : B.correct)
    (hl : (855/1000:ℝ)^2 ≤ s) (hu : s ≤ (131/100:ℝ)^2) (hn : s ≠ 1) :
    36*penal Real.sqrt s < Dcost + lj (alpha B) s - (exactKernel hb).H B s := by
  have h := actual_law hb
  have hp := actual_tracks hb
  have hi := Set.uIcc_subset_Icc (show (1:ℝ) ∈ Set.Icc ((855/1000:ℝ)^2) ((131/100:ℝ)^2)
    by norm_num [Set.mem_Icc]) (show s ∈ Set.Icc ((855/1000:ℝ)^2) ((131/100:ℝ)^2) from ⟨hl,hu⟩)
  have ht (t : ℝ) (hx : t ∈ Set.uIcc 1 s) : 0 < t := by linarith [(hi hx).1]
  have he := strict_anchor (Short.touch h).1 (Short.touch h).2
    (fun t hx => Short.margin_diff h (ht t hx))
    (fun t hx => ⟨_,Short.tangent_diff h (ht t hx),div_pos
      (strict_curve h.bulk hp _ (hi hx).1 (hi hx).2) (pow_pos (ht t hx) _)⟩) hn
  have hs : 0 < s := by linarith
  rw [Short.margin,Short.unweighted h hs,Short.scaled_eq hs] at he
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith only [he]

end Interpolation

end PlanarLJ.Spectral
