import InterpCouple
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def freeC : ℝ := 0.15364
def slowP : ℝ := 0.0014365
def repCap : ℝ := 0.000000000245
def fastCap : ℝ := 7/10^15
def tailCap : ℝ := 2.5/10^8
def sourceCap := slowP * (1.27/10^7) + 1.1/10^28 + (repCap+fastCap)*freeC

/-- Rows and columns are separated by scale. The two signs share all
five maps. Fixed columns have already been moved into r and s. -/
structure System (ι κ : Type) where
  T : Matrix ι ι ℝ
  B : ι → κ → ℝ
  D : κ → κ → ℝ
  A : κ → ι → ℝ
  C : κ → ι → ℝ
  r : Bool → ι → ℝ
  s : Bool → κ → ℝ

namespace System
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
variable (S : System ι κ)

def rhs := both (fun b => entries (S.r b))

/-- The numerical input consists of column/residual inequalities only.
The trial vector can be rounded. -/
structure Bounds where
  inverse : Split S.T
  trial : Twin ι
  radius : ℝ
  residual : ‖couple S.T trial - S.rhs‖ ≤ radius
  size : ‖trial‖ + (16.16+3.89)*radius + freeC ≤ 1.294
  finite : ColBound S.B 376
  tail : ColBound S.D tailCap
  repeats : ColBound S.A repCap
  exchange : ColBound S.C fastCap
  source : ∀ b, Budget (S.s b) sourceCap

def Solves (x : Twin ι) (w : Twin κ) : Prop :=
  (∀ b i, side b x i + mv S.T (side (!b) x) i =
    S.r b i - act S.B (side (!b) w) i) ∧
  (∀ b i, side b w i = S.s b i -
    (act S.A (side b x) i + act S.C (side (!b) x) i + act S.D (side (!b) w) i))

variable {S} (h : S.Bounds)

namespace Bounds

def adjusted (w : Twin κ) := both fun b => entries (S.r b) - h.finite.run (side (!b) w)
def fast (w : Twin κ) := splitSolve S.T (h.adjusted w)
def update (x : Twin ι) (w : Twin κ) :=
  both fun b => (h.source b).seq -
    (h.repeats.run (side b x) + h.exchange.run (side (!b) x) + h.tail.run (side (!b) w))

theorem at_zero : h.adjusted 0 = S.rhs := by
  apply twin_ext
  intro b
  simp only [adjusted,rhs,side_both,side_zero,ColBound.zero,sub_zero]

theorem trial_bound : ‖h.trial - h.fast 0‖ ≤ (16.16+3.89)*h.radius := by
  rw [fast,h.at_zero]
  exact (h.inverse.defect _ _).trans
    (mul_le_mul_of_nonneg_left h.residual (by norm_num))

theorem initial : ‖h.fast 0‖ + freeC ≤ 1.294 := by
  have hd := norm_le_norm_sub_add (h.fast 0) h.trial
  rw [norm_sub_rev] at hd
  linarith only [hd,h.trial_bound,h.size]

theorem solve_lip (w w' : Twin κ) :
    ‖h.fast w - h.fast w'‖ ≤ (16.16+3.89)*376*‖w-w'‖ := by
  refine (h.inverse.lip _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply twin_le
  intro b
  rw [side_sub,adjusted,adjusted,side_both,side_both,sub_sub_sub_cancel_left,norm_sub_rev]
  apply (h.finite.lip _ _).trans
  rw [← side_sub]
  exact mul_le_mul_of_nonneg_left (side_le _ _) (by norm_num)

theorem move_lip (x x' : Twin ι) (w w' : Twin κ) :
    ‖h.update x w - h.update x' w'‖ ≤ (repCap+fastCap)*‖x-x'‖ + tailCap*‖w-w'‖ := by
  apply twin_le
  intro b
  simp only [side_sub,update,side_both,sub_sub_sub_cancel_left]
  rw [norm_sub_rev,add_sub_add_comm,add_sub_add_comm (h.repeats.run _),add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · refine (h.repeats.lip _ _).trans ?_
    rw [← side_sub]
    exact mul_le_mul_of_nonneg_left (side_le _ _) (by norm_num [repCap])
  · refine (h.exchange.lip _ _).trans ?_
    rw [← side_sub]
    exact mul_le_mul_of_nonneg_left (side_le _ _) (by norm_num [fastCap])
  · refine (h.tail.lip _ _).trans ?_
    rw [← side_sub]
    exact mul_le_mul_of_nonneg_left (side_le _ _) (by norm_num [tailCap])

theorem origin : ‖h.update 0 0‖ ≤ sourceCap := by
  apply twin_le
  intro b
  simp only [update,side_both,side_zero,ColBound.zero,add_zero,sub_zero]
  exact (h.source b).bound

def blocks : Blocks (Twin ι) (Twin κ) where
  finite := h.fast
  feedback := h.update
  fixedMass := freeC
  base := h.initial
  solve := h.solve_lip
  move := h.move_lip
  fixed := h.origin

theorem equations (x : Twin ι) (w : Twin κ) :
    S.Solves x w ↔ x = h.fast w ∧ w = h.update x w := by
  have e₁ : x = h.fast w ↔ couple S.T x = h.adjusted w := by
    refine ⟨fun he => ?_,fun he => h.inverse.unique he⟩
    rw [he,fast,h.inverse.solve]
  rw [e₁,Solves]
  apply and_congr
  · constructor
    · intro he
      apply twin_ext
      intro b
      apply lp.ext
      funext i
      rw [couple_side,adjusted,side_both,lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,
        Pi.add_apply,h.finite.at_row]
      exact he b i
    intro he b i
    have hh := congrArg (fun z => side b z i) he
    simp only [couple_side,adjusted,side_both,lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,
      Pi.add_apply,h.finite.at_row,entries_apply] at hh
    exact hh
  constructor
  · intro he
    apply twin_ext
    intro b
    apply lp.ext
    funext i
    simp only [update,side_both,lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,Pi.add_apply,
      ColBound.at_row,Budget.apply]
    exact he b i
  intro he b i
  have hh := congrArg (fun z => side b z i) he
  simp only [update,side_both,lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,Pi.add_apply,
    ColBound.at_row,Budget.apply] at hh
  exact hh

end Bounds

end System

end Interpolation

end PlanarLJ.Spectral
