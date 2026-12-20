import InterpJet
import GaussBasis
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {n a : ℤ}

theorem cof_other (hm : Mark n) (ha : a ≠ n%36) :
    cof a n = 0 ∧ HasDerivAt (cof a) 0 (n:ℝ) := by
  have hv : cof a n = 0 := by
    have hs := sin_self n
    unfold φ at hs
    unfold cof
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha.symm,hm⟩)
    simp [hs]
  have hd : DifferentiableAt ℝ (cof a) (n:ℝ) := by
    unfold cof
    exact DifferentiableAt.fun_finset_prod (fun _ _ => by fun_prop)
  have hl : IsLocalMin (cof a) (n:ℝ) :=
    Eventually.of_forall fun _ => hv.trans_le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  exact ⟨hv,hl.deriv_eq_zero ▸ hd.hasDerivAt⟩

theorem fast_data (hm : Mark n) (x y : ℝ) (a : ℤ) :
    DataAt n (fun s => x * fastC a s + y * fastL a s)
      (if a = n%36 then x else 0) (if a = n%36 then y else 0) := by
  by_cases ha : a = n%36
  · subst a
    have hC : DataAt n (fastC (n%36)) 1 0 :=
      ⟨(mul_one _).symm,by simpa using fastC_diff n⟩
    have hL : DataAt n (fastL (n%36)) 0 1 :=
      ⟨by simpa using fastL_zero n,by simpa using fastL_diff n⟩
    simpa using (hC.scale x).add (hL.scale y)
  rw [if_neg ha,if_neg ha]
  obtain ⟨hv,hd⟩ := cof_other hm ha
  have hh : DataAt n (cof a) 0 0 := DataAt.zero hv hd
  have hc : DataAt n (fastC a) 0 0 := by simpa using hh.scale (4*(Real.pi/36)^2)
  have hl : DataAt n (fastL a) 0 0 := by
    have hf : DifferentiableAt ℝ (fun s : ℝ =>
        2*(Real.pi/36)*Real.sin (2*(Real.pi/36*(s-a)))) (n:ℝ) := by fun_prop
    apply DataAt.zero (by simp [fastL,hv])
    exact (hf.hasDerivAt.fun_mul hd).congr_deriv (by rw [hv]; ring)
  simpa using (hc.scale x).add (hl.scale y)

theorem fast_part_data (hm : Mark n) (x y : ℤ → ℝ) :
    DataAt n (fastPart x y) (x (n%36)) (y (n%36)) := by
  have h := DataAt.sum residues
    (fun a s => x a * fastC a s + y a * fastL a s)
    (fun a => if a = n%36 then x a else 0)
    (fun a => if a = n%36 then y a else 0)
    (fun a _ => fast_data hm (x a) (y a) a)
  have hn : n%36 ∈ residues := hm
  simpa [fastPart,hn] using h

end Interpolation

end PlanarLJ.Spectral
