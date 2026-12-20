import InterpSmooth
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {x : Twin Slot} {w : Twin Tail} {n : ℤ}

def residual (B : Bulk ℝ) (x : Twin Slot) (w : Twin Tail) (b : Bool) (n : ℤ) (s : ℝ) :=
  raw B b n s - (part B x w b).band.U s - (part B x w (!b)).band.V B.b s

theorem Fits.vanish (h : Fits B x w) (hb : B.correct) (b : Bool) (hm : Mark n) (hn : 1 ≤ n) :
    residual B x w b n n = 0 ∧ HasDerivAt (residual B x w b n) 0 (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₀ := (reg_raw hb b n).diff hp
  have h₁ := (reg_band (part B x w b).band).diff hp
  have h₂ := (reg_transform (part B x w (!b)).band hb).diff hp
  apply double_zero (v := rowRate n) ((h₀.sub h₁).sub h₂)
  intro d
  have he := h.1 b n hm hn d
  unfold matching at he
  rw [Pi.sub_def,sample_sub _ _ (h₀.sub h₁) h₂,Pi.sub_def,sample_sub _ _ h₀ h₁,← he]
  ring

def sign (b : Bool) : ℝ := if b then -1 else 1

def contactFun (B : Bulk ℝ) (K : Kernel) (b : Bool) (n : ℤ) :=
  if b then weightedDual (K.V B) else direct B (K.H B) rate (if n = 1 then Dcost else 0)

theorem signed_residual (b : Bool) (n : ℤ) :
    contactFun B (actual B x w) b n =
      fun s => sign b * Real.exp (rate*s) * residual B x w b n s := by
  funext s
  cases b <;> simp [contactFun,actual,weightedDual,direct,sign,residual,raw,Kernel.H,Kernel.V] <;>
    ring

theorem Fits.contact (h : Fits B x w) (hb : B.correct) (b : Bool) (hm : Mark n) (hn : 1 ≤ n) :
    contactFun B (actual B x w) b n n = 0 ∧
    HasDerivAt (contactFun B (actual B x w) b n) 0 (n:ℝ) := by
  obtain ⟨hv,hd⟩ := h.vanish hb b hm hn
  rw [signed_residual]
  have he := (((hasDerivAt_id' (n:ℝ)).const_mul rate).exp).const_mul (sign b)
  exact ⟨by simp [hv],(he.fun_mul hd).congr_deriv (by simp [hv])⟩

structure ContactsAt (B : Bulk ℝ) (K : Kernel) : Prop where
  dual : Contacts (weightedDual (K.V B)) 1
  directSide : Contacts (direct B (K.H B) rate 0) 2
  first : direct B (K.H B) rate Dcost 1 = 0 ∧ HasDerivAt (direct B (K.H B) rate Dcost) 0 1

theorem Fits.contacts (h : Fits B x w) (hb : B.correct) :
    ContactsAt B (actual B x w) := by
  constructor
  · rintro s ⟨n,rfl,hm⟩ hn
    exact h.contact hb true hm (by exact_mod_cast hn)
  · rintro s ⟨n,rfl,hm⟩ hn
    have ht : 2 ≤ n := by exact_mod_cast hn
    simpa only [contactFun,Bool.false_eq_true,if_false,if_neg (show n ≠ 1 by omega)]
      using h.contact hb false hm (by omega)
  · simpa only [contactFun,Bool.false_eq_true,if_false,if_pos rfl,Int.cast_one] using
      h.contact hb false (by unfold Mark; decide : Mark 1) le_rfl

/-- The coefficients of an interpolant are unique on the specified
support. This statement does not require any sign test between nodes. -/
theorem interpolant_unique (hb : B.correct) (h : (matrix B).Bounds) :
    ∃! p : Twin Slot × Twin Tail, Fits B p.1 p.2 := by
  refine ⟨(h.solution.x,h.solution.w),
    (fits_iff _ _ hb h).mp h.solution.equations,?_⟩
  rintro ⟨x',w'⟩ hp
  exact Prod.ext_iff.mpr (h.unique ((fits_iff x' w' hb h).mpr hp) h.solution.equations)

def interpolant (h : (matrix B).Bounds) := actual B h.solution.x h.solution.w

theorem interpolant_contacts (hb : B.correct) (h : (matrix B).Bounds) :
    ContactsAt B (interpolant h) :=
  ((fits_iff _ _ hb h).mp h.solution.equations).contacts hb

end Interpolation

end PlanarLJ.Spectral
