import InterpContacts
import SpecTarget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Scalar inequalities left after interpolation and regularity. -/
def Strip (f : ℝ → ℝ) (u : ℝ) (xs : List Band) : Prop :=
  ∀ i ∈ xs, ∀ r ∈ i.rows,
    Taylor (if i.node = 0 then f else deriv (deriv f)) r (u*r.lower)

def LowerTail (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ t, 29/2 ≤ t →
    -(2*u)*(if t < 23 then 0.00115 else 0.0000058) ≤ deriv (deriv (residuePart f u)) t

def FirstStrip (f : ℝ → ℝ) : Prop :=
  ∀ i ∈ jetRows, ∀ r ∈ i.rows, 0 < r.lo ∧ ∃ q : ℝ, 0 ≤ q ∧
    Taylor (deriv (deriv f)) r (Real.exp (rate*r.hi)*q) ∧
    r.lower ≤ q/2*PlanarLJ.Spectral.weight r.lo - 36

structure Tests (B : Bulk ℝ) (K : Kernel) : Prop where
  start : ∀ s ∈ Set.Ioo (0:ℝ) (1/1000), 0.58*unitCost B ≤ deriv (weightedDual (K.V B)) s
  spec : Strip (weightedDual (K.V B)) (unitCost B) dualRows
  real : Strip (direct B (K.H B) rate 0) (unitCost B) directRows
  specTail : LowerTail (weightedDual (K.V B)) (unitCost B)
  realTail : LowerTail (direct B (K.H B) rate 0) (unitCost B)
  left : ValueTests (direct B (K.H B) rate Dcost) rate leftRows
  jet : FirstStrip (direct B (K.H B) rate Dcost)
  right : ValueTests (direct B (K.H B) rate Dcost) rate rightRows
  overlap : OverlapTests (direct B (K.H B) rate Dcost) rate

theorem strip_profile {f : ℝ → ℝ} {u : ℝ} {xs : List Band}
    (hf : Regular f) (hp : ∀ i ∈ xs, 0 < i.a) (h : Strip f u xs) : Profile f u xs := by
  intro i hi
  split
  · rename_i e
    simpa only [if_pos e] using h i hi
  rename_i e
  refine ⟨fun s hs => hf.twice (lt_of_lt_of_le ?_ hs.1),by simpa only [if_neg e] using h i hi⟩
  have := hp i hi
  unfold tick
  positivity

theorem reg_principal : Regular principal := by
  unfold Regular principal
  fun_prop

theorem lower_test {f : ℝ → ℝ} {u : ℝ} (hf : Regular f) (h : LowerTail f u) : TailTest f u := by
  have hr : Regular (residuePart f u) :=
    ContDiffOn.sub hf (ContDiffOn.mul contDiffOn_const reg_principal)
  exact fun s hs => ⟨hr.twice (by linarith),h s hs⟩

variable {B : Bulk ℝ} {K : Kernel}

def Tests.witness (ht : Tests B K) (hb : B.correct) (hc : ContactsAt B K) : Witness B where
  K := K
  dualNodes := hc.dual
  directNodes := hc.directSide
  start s hs := ⟨_,((reg_weighted K hb).twice hs.1).1,ht.start s hs⟩
  spec := strip_profile (reg_weighted K hb) (by decide +kernel) ht.spec
  real := strip_profile (reg_direct K hb 0) (by decide +kernel) ht.real
  specTail := lower_test (reg_weighted K hb) ht.specTail
  realTail := lower_test (reg_direct K hb 0) ht.realTail
  left := ht.left
  jet := ⟨hc.first.1,hc.first.2.deriv,fun s hs =>
    (reg_direct K hb Dcost).twice (by linarith [hs.1]),ht.jet⟩
  right := ht.right
  overlap := ht.overlap

/-- No coefficient vector, fixed point, contact or differentiability
hypothesis is required of the numerical certificate. -/
structure Certificate (B : Bulk ℝ) where
  bounds : (matrix B).Bounds
  tests : Tests B (interpolant bounds)

def Certificate.witness (c : Certificate B) (hb : B.correct) : Witness B :=
  c.tests.witness hb (interpolant_contacts hb c.bounds)

theorem comparison_of_interpolation (hb : B.correct) (h : Nonempty (Certificate B)) :
    Nonempty (Comparison B Real.sqrt) :=
  comparison_of_witness hb (h.map fun c => c.witness hb)

theorem selection_from_interpolation
    (spec : ∀ B : Bulk ℝ, B.correct → Nonempty (Certificate B))
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget :=
  selection_two (fun B hb => comparison_of_interpolation hb (spec B hb)) profiles

end Interpolation

end PlanarLJ.Spectral
