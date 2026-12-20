import InterpDirect
import InterpDFT
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def slow (b : Bool) := if b then slowP else -slowP

def spike (a : ℤ) (e : Bool) (r : ℤ) (d : Bool) : ℝ :=
  if r = a ∧ d = e then 1 else 0

def coor (x : Seq₁ Slot) (r : ℤ) (d : Bool) :=
  freeC * spike 0 false r d + ∑ j : Slot, x j * spike (early j.1) j.2 r d

def masked (w : Seq₁ Tail) (i : ℕ) (d : Bool) :=
  if Active i then w (i,d) else 0

theorem mask_sum (w : Seq₁ Tail) (d : Bool) (u : ℝ) :
    Summable (fun i => |u * masked w i d|) := by
  have hs := (sum_abs w).summable.comp_injective (i := fun i : ℕ => (i,d))
    (by intro i k he; exact congrArg Prod.fst he)
  apply (hs.mul_left |u|).of_nonneg_of_le (fun i => abs_nonneg _) _
  intro i
  rw [masked,abs_mul]
  by_cases hi : Active i
  · simp [hi]
  · simp only [hi,if_false,abs_zero,mul_zero,Function.comp_apply]
    positivity

/-- One physical family. The finite and tail sections use the same scale.
Slots outside the arithmetic mask have no column and carry no mass. -/
def family (u : ℝ) (b : Bool) (x : Seq₁ Slot) (w : Seq₁ Tail) : Basis where
  x r := u * coor x r false
  y r := u * coor x r true
  p := u * slow b
  n i := late i
  node i := mark_node (late_mark i)
  c i := u * masked w i false
  l i := u * masked w i true
  hc := mask_sum w false u
  hl := mask_sum w true u

variable (u : ℝ) (b : Bool) (x : Seq₁ Slot) (w : Seq₁ Tail)

theorem coor_early (i : Fin 10) (d : Bool) : coor x (early i) d = x (i,d) := by
  have hn : early i ≠ 0 := by have := early_data i; omega
  have he (j : Slot) : early i = early j.1 ∧ d = j.2 ↔ (i,d) = j := by
    simp [early_inj.eq_iff,Prod.ext_iff]
  simp [coor,spike,hn,he]

theorem hit_early (i : Fin 10) (v : ℕ → ℝ) :
    hit (family u b x w) (early i) v = 0 := by
  unfold hit
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  intro k
  have hn : (late k : ℝ) ≠ early i := by exact_mod_cast no_collision i k
  exact if_neg hn

theorem hit_late (i : ℕ) (hi : Active i) (v : ℕ → ℝ) :
    hit (family u b x w) (late i) v = v i := by
  rw [hit,tsum_eq_single i]
  · exact if_pos rfl
  intro k hk
  have hn : late k ≠ late i := (late_inj hi k).not.mpr hk
  exact if_neg (by change (late k:ℝ) ≠ ↑(late i); exact_mod_cast hn)

theorem early_pos (i : Fin 10) : 0 < (early i:ℝ) := by
  exact_mod_cast (show 0 < early i by have := early_data i; omega)

theorem late_pos (i : ℕ) (hi : Active i) : 0 < (late i:ℝ) := by
  exact_mod_cast (show 0 < late i by have := late_gap i hi; omega)

theorem family_early (i : Slot) :
    sample (early i.1) 0.54 (family u b x w).band.U i.2 = u * x i := by
  rcases i with ⟨i,d⟩
  rw [read_direct _ (early_mark i) (early_pos i),hit_early,hit_early,transport_zero,add_zero,
    transport_same,early_mod]
  cases d <;> simp [family,coor_early]

def repeatCol (n : ℤ) (d : Bool) (a : ℤ) (e : Bool) :=
  transport n 0.54 0.34 (spike a e (n%36) false) (spike a e (n%36) true) d

def finiteAct (x : Seq₁ Slot) (f : ℤ → Bool → ℝ) :=
  freeC * f 0 false + ∑ j : Slot, x j * f (early j.1) j.2

theorem repeat_eq (n : ℤ) (d : Bool) :
    transport n 0.54 0.34 (coor x (n%36) false) (coor x (n%36) true) d =
      finiteAct x (repeatCol n d) := by
  rw [coor,coor,transport_add,transport_scale,finiteAct]
  congr 1
  cases d <;> simp only [transport,repeatCol,Bool.false_eq_true,if_false,if_true,
    Finset.mul_sum,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> ring

theorem family_late (i : Tail) (hi : Active i.1) :
    sample (late i.1) 0.34 (family u b x w).band.U i.2 =
      u * (finiteAct x (repeatCol (late i.1) i.2) + w i) := by
  rcases i with ⟨i,d⟩
  simp only at hi ⊢
  rw [read_direct _ (late_mark i) (late_pos i hi),hit_late _ _ _ _ _ hi,
    hit_late _ _ _ _ _ hi,transport_same]
  simp only [family,masked,if_pos hi,transport_scale,repeat_eq]
  cases d <;> simp [mul_add]

end Interpolation

end PlanarLJ.Spectral
