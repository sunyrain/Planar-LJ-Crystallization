import NumHints
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Hints

def absSum (f : Slot → BallR) := foldR slots fun i => (f i).abs

theorem absSum_ok (f : Slot → BallR) (g : Slot → ℝ)
    (h : ∀ i, (f i).Holds (g i)) : (absSum f).Holds (∑ i, |g i|) :=
  sum_slots _ _ (fun i => (h i).abs)

def normCheck (f : Slot → Slot → BallR) (a : BallR) :=
  slots.all fun j => a.above (absSum fun i => f i j)

theorem normCheck_ok (f : Slot → Slot → BallR) (g : Slot → Slot → ℝ)
    (h : ∀ i j, (f i j).Holds (g i j)) {a : BallR} {C : ℝ} (hc : a.Holds C)
    (he : normCheck f a = true) : ColBound g C := by
  intro j
  rw [budget_finite]
  exact (absSum_ok _ _ (fun i => h i j)).le hc (List.all_eq_true.mp he j (slots_mem j))

def P (s : Bool) : Matrix Slot Slot ℝ := fun i j => amount (pre s i j)
def pB (s : Bool) (i j : Slot) := scaled (pre s i j) 0
def idB (i j : Slot) := if i = j then BallR.constant 1 else BallR.constant 0
def mB (s : Bool) (i j : Slot) :=
  if s then (idB i j).add (entry i (idx j)) else (idB i j).sub (entry i (idx j))
def product (s : Bool) (i j : Slot) :=
  foldR slots fun k => (pB s i k).mul (mB s k j)
def defectB (s : Bool) (i j : Slot) := (idB i j).sub (product s i j)
def normCap (s : Bool) : ℝ := if s then 16.16 else 3.89
def system (T : Matrix Slot Slot ℝ) (s : Bool) := if s then 1+T else 1-T

theorem id_ok (i j : Slot) : (idB i j).Holds ((1:Matrix Slot Slot ℝ) i j) := by
  rw [Matrix.one_apply,idB]
  split
  · exact BallR.one
  exact BallR.zero

variable {T : Matrix Slot Slot ℝ}
def Enclosed (T : Matrix Slot Slot ℝ) := ∀ i j, (entry i (idx j)).Holds (T i j)

theorem m_ok (h : Enclosed T) (s : Bool) (i j : Slot) :
    (mB s i j).Holds (system T s i j) := by
  cases s
  · exact (id_ok i j).sub (h i j)
  exact (id_ok i j).add (h i j)

theorem defect_ok (h : Enclosed T) (s : Bool) (i j : Slot) :
    (defectB s i j).Holds ((1-P s * system T s) i j) := by
  apply (id_ok i j).sub
  rw [Matrix.mul_apply]
  exact sum_slots _ _ (fun k => (exact_hint (pre s i k)).mul (m_ok h s k j))

def tolerance := BallR.frac 1 100000
def factorB (s : Bool) := if s then BallR.frac 1616 100 else BallR.frac 389 100
def test (s : Bool) :=
  normCheck (pB s) ((factorB s).mul ((BallR.constant 1).sub tolerance)) &&
  normCheck (defectB s) tolerance

theorem tolerance_ok : tolerance.Holds (1/100000) := by
  norm_num [tolerance,BallR.Holds,BallR.frac,BallR.scale]

theorem factorB_ok (s : Bool) : (factorB s).Holds (normCap s) := by
  cases s <;> norm_num [factorB,normCap,BallR.Holds,BallR.frac,BallR.scale]

def approx (h : Enclosed T) (s : Bool) (he : test s = true) :
    Approx (system T s) (normCap s) where
  P := P s
  ε := 1/100000
  small := by norm_num
  size := normCheck_ok (pB s) (P s) (fun i j => exact_hint (pre s i j))
    ((factorB_ok s).mul (BallR.one.sub tolerance_ok)) (Bool.and_eq_true_iff.mp he).1
  residual := normCheck_ok _ _ (defect_ok h s) tolerance_ok (Bool.and_eq_true_iff.mp he).2

end Hints

end Interpolation

end PlanarLJ.Spectral
