import InterpSolve
import SpecNodes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The actual ten adjustable fast nodes. false is the value, true is
the corrected slope. Tail slot i is active exactly at n=i+25 in the mask. -/
abbrev Slot := Fin 10 × Bool
abbrev Tail := ℕ × Bool

def early (i : Fin 10) : ℤ := ![1,3,4,7,9,12,13,16,19,21] i

def Active (i : ℕ) : Prop := ((i:ℤ)+25)%36 ∈ residues
instance (i : ℕ) : Decidable (Active i) := by unfold Active; infer_instance

def late (i : ℕ) : ℤ := if Active i then i+25 else 0
def Mark (n : ℤ) : Prop := n%36 ∈ residues

theorem mark_node {n : ℤ} (h : Mark n) : Node (n:ℝ) := ⟨n,rfl,h⟩

theorem early_data (i : Fin 10) :
    1 ≤ early i ∧ early i ≤ 21 ∧ early i ∈ residues := by
  revert i
  decide +kernel

theorem early_inj : Function.Injective early := by
  intro i j
  exact (by decide +kernel : ∀ i j, early i = early j → i = j) i j

theorem early_mod (i : Fin 10) : early i % 36 = early i := by
  have h := early_data i
  omega

theorem early_mark (i : Fin 10) : Mark (early i) := by
  rw [Mark,early_mod]
  exact (early_data i).2.2

theorem late_mark (i : ℕ) : Mark (late i) := by
  rw [Mark,late]
  split
  · assumption
  · decide

theorem late_nonneg (i : ℕ) : 0 ≤ late i := by unfold late; split <;> omega

theorem late_gap (i : ℕ) (hi : Active i) : 25 ≤ late i := by
  rw [late,if_pos hi]; omega

theorem late_inj {i : ℕ} (hi : Active i) (k : ℕ) : late k = late i ↔ k = i := by
  rw [late,late,if_pos hi]
  split
  · omega
  · rename_i hk
    have : k ≠ i := fun e => hk (e.symm ▸ hi)
    omega

theorem no_collision (i : Fin 10) (k : ℕ) : late k ≠ early i := by
  have h := early_data i
  unfold late
  split <;> omega

theorem mark_cases {n : ℤ} (hm : Mark n) (hp : 1 ≤ n) :
    (∃ i, n = early i) ∨ (∃ i, Active i ∧ n = late i) := by
  by_cases h : n < 25
  · have he : ∀ k : Fin 25, k.val ≠ 0 → (k.val:ℤ) ∈ residues →
        ∃ i, (k.val:ℤ) = early i := by decide +kernel
    rw [Mark,Int.emod_eq_of_lt (by omega) (by omega)] at hm
    let k : Fin 25 := ⟨n.toNat,by omega⟩
    have hk : (k.val:ℤ) = n := by dsimp [k]; omega
    left
    simpa only [hk] using he k (by omega) (hk.symm ▸ hm)
  · let i := (n-25).toNat
    have hi : (i:ℤ)+25 = n := by dsimp [i]; omega
    have ha : Active i := by rw [Active,hi]; exact hm
    exact Or.inr ⟨i,ha,by rw [late,if_pos ha,hi]⟩

theorem residue_range {a : ℤ} (ha : a ∈ residues) : 0 ≤ a ∧ a < 36 :=
  (by decide +kernel : ∀ a ∈ residues, 0 ≤ a ∧ a < 36) a ha

theorem node_distance {n m : ℤ} (hne : n ≠ m) : 1 ≤ |(n:ℝ)-m| := by
  have h : 1 ≤ |n-m| := by rw [le_abs]; omega
  exact_mod_cast h

end Interpolation

end PlanarLJ.Spectral
