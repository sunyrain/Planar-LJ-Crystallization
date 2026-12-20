import InterpDual
import SpecBridge
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Only the direct row at squared distance one is shifted. -/
def raw (B : Bulk ℝ) (b : Bool) (n : ℤ) (s : ℝ) :=
  if b then -baseV B s else (if n = 1 then Dcost else 0) + lj (alpha B) s - baseH B s

def target (B : Bulk ℝ) (b : Bool) (n : ℤ) (v : ℝ) (d : Bool) :=
  sample n v (raw B b n) d / unitCost B

def source (B : Bulk ℝ) (b : Bool) (n : ℤ) (v : ℝ) (d : Bool) :=
  target B b n v d - freeC * fastCol n v d B.b 0 false -
    slow (!b) * slowCol n v d B.b

def rowFin (f : ℤ → Bool → ℝ) (j : Slot) := f (early j.1) j.2

def restrictRow (i : Tail) (f : ℤ → Bool → ℝ) :=
  if Active i.1 then f (late i.1) i.2 else 0

def finiteKernel (β : ℝ) : Matrix Slot Slot ℝ :=
  fun i => rowFin (fastCol (early i.1) 0.54 i.2 β)

/-- Concrete coefficients of the coupled system, including all fixed
columns. The inactive tail equations are exactly wᵢ=0. -/
def matrix (B : Bulk ℝ) : System Slot Tail where
  T := finiteKernel B.b
  B i := rationalCol (early i.1) 0.54 i.2 B.b
  D i j := restrictRow i fun n d => rationalCol n 0.34 d B.b j
  A i j := restrictRow i fun n d => rowFin (repeatCol n d) j
  C i j := restrictRow i fun n d => rowFin (fastCol n 0.34 d B.b) j
  r b i := source B b (early i.1) 0.54 i.2
  s b i := restrictRow i fun n d => source B b n 0.34 d - freeC * repeatCol n d 0 false

def part (B : Bulk ℝ) (x : Twin Slot) (w : Twin Tail) (b : Bool) :=
  family (unitCost B) b (side b x) (side b w)

def actual (B : Bulk ℝ) (x : Twin Slot) (w : Twin Tail) : Kernel :=
  ⟨part B x w false,part B x w true⟩

def matching (B : Bulk ℝ) (x : Twin Slot) (w : Twin Tail) (b : Bool)
    (n : ℤ) (v : ℝ) (d : Bool) : Prop :=
  sample n v (part B x w b).band.U d + sample n v ((part B x w (!b)).band.V B.b) d =
    sample n v (raw B b n) d

variable {B : Bulk ℝ} (x : Twin Slot) (w : Twin Tail) (b : Bool)

theorem act_finite (f : ℤ → Bool → ℝ) {ι : Type} (M : ι → Slot → ℝ) (i : ι)
    (he : ∀ j, M i j = rowFin f j) :
    finiteAct (side b x) f = freeC * f 0 false + act M (side b x) i := by
  simp only [finiteAct,act,tsum_fintype,he,rowFin]

theorem first_act (β : ℝ) (i : Slot) :
    finiteAct (side b x) (fastCol (early i.1) 0.54 i.2 β) =
    freeC * fastCol (early i.1) 0.54 i.2 β 0 false +
      mv (finiteKernel β) (side b x) i := by
  rw [finiteAct,mv_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem inactive (i : Tail) (hi : ¬ Active i.1) :
    side b w i = (matrix B).s b i -
      (act (matrix B).A (side b x) i + act (matrix B).C (side (!b) x) i +
        act (matrix B).D (side (!b) w) i) ↔ side b w i = 0 := by
  simp [matrix,restrictRow,hi,act]

theorem fast_row (hb : B.correct) (h : (matrix B).Bounds) (i : Slot) :
    side b x i + mv (matrix B).T (side (!b) x) i =
      (matrix B).r b i - act (matrix B).B (side (!b) w) i ↔
    matching B x w b (early i.1) 0.54 i.2 := by
  have ht : Summable (fun j => side (!b) w j * rationalCol (early i.1) 0.54 i.2 B.b j) :=
    (h.finite.trace (side (!b) w) i).summable
  rw [matching,part,part,family_early,read_dual _ _ _ _ _ _ hb.1 (early_pos i.1) ht,
    first_act]
  simp only [matrix,source,target,act,tailAct]
  rw [← mul_add,mul_comm (unitCost B),← eq_div_iff (unit_pos hb).ne']
  constructor <;> intro e <;> linarith only [e]

theorem tail_row (hb : B.correct) (h : (matrix B).Bounds) (i : Tail) (hi : Active i.1) :
    side b w i = (matrix B).s b i -
      (act (matrix B).A (side b x) i + act (matrix B).C (side (!b) x) i +
        act (matrix B).D (side (!b) w) i) ↔
    matching B x w b (late i.1) 0.34 i.2 := by
  have ht : Summable (fun j => side (!b) w j * rationalCol (late i.1) 0.34 i.2 B.b j) := by
    simpa only [matrix,restrictRow,if_pos hi] using (h.tail.trace (side (!b) w) i).summable
  rw [matching,part,part,family_late _ _ _ _ i hi,
    read_dual _ _ _ _ _ _ hb.1 (late_pos i.1 hi) ht,
    act_finite x b _ (matrix B).A i (fun _ => if_pos hi),
    act_finite x (!b) _ (matrix B).C i (fun _ => if_pos hi)]
  have hr : tailAct (side (!b) w) (rationalCol (late i.1) 0.34 i.2 B.b) =
      act (matrix B).D (side (!b) w) i := by
    simp only [tailAct,act,matrix,restrictRow,if_pos hi]
  rw [hr,← mul_add,mul_comm (unitCost B),← eq_div_iff (unit_pos hb).ne']
  have he : (matrix B).s b i =
      source B b (late i.1) 0.34 i.2 - freeC * repeatCol (late i.1) i.2 0 false := if_pos hi
  rw [he,source,target]
  constructor <;> intro e <;> linarith only [e]

def rowRate (n : ℤ) : ℝ := if n < 25 then 0.54 else 0.34

def Fits (B : Bulk ℝ) (x : Twin Slot) (w : Twin Tail) : Prop :=
  (∀ b n, Mark n → 1 ≤ n → ∀ d, matching B x w b n (rowRate n) d) ∧
  (∀ b i, ¬ Active i.1 → side b w i = 0)

theorem fits_iff (hb : B.correct) (h : (matrix B).Bounds) :
    (matrix B).Solves x w ↔ Fits B x w := by
  constructor
  · rintro ⟨hf,ht⟩
    refine ⟨?_,fun b i hi => (inactive x w b i hi (B := B)).mp (ht b i)⟩
    intro b n hm hn d
    rcases mark_cases hm hn with ⟨i,rfl⟩|⟨i,hi,rfl⟩
    · rw [rowRate,if_pos (by have := early_data i; omega)]
      exact (fast_row x w b hb h (i,d)).mp (hf _ _)
    rw [rowRate,if_neg (not_lt.mpr (late_gap _ hi))]
    exact (tail_row x w b hb h (i,d) hi).mp (ht _ _)
  · rintro ⟨hr,hw⟩
    constructor
    · intro b i
      apply (fast_row x w b hb h i).mpr
      simpa only [rowRate,if_pos (show early i.1 < 25 by have := early_data i.1; omega)]
        using hr b _ (early_mark i.1) (early_data i.1).1 i.2
    intro b i
    by_cases hi : Active i.1
    · apply (tail_row x w b hb h i hi).mpr
      simpa only [rowRate,if_neg (not_lt.mpr (late_gap _ hi))]
        using hr b _ (late_mark i.1) (by have := late_gap _ hi; omega) i.2
    exact (inactive x w b i hi).mpr (hw _ _ hi)

end Interpolation

end PlanarLJ.Spectral
