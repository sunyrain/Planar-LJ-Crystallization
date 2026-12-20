import SignScan
import SignProofGuide
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- The adjacent ranges below are given in ten-thousandths. Their
endpoints are indices, so composition checks both sides of every join. -/
def Span (b : Bool) (l r : ℕ) : Prop := ∀ {B : Bulk ℝ} {K : Kernel} {p : ProfileJet},
  SignLaw B K p → Tracks B p → ∀ s ∈ Set.Icc (markAt (l*10000)) (markAt (r*10000)),
  0 ≤ p b false 0 s ∧ (¬ Node s → 0 < p b false 0 s)

namespace Span

variable {b : Bool} {l m r : ℕ}

theorem join (hl : Span b l m) (hr : Span b m r) : Span b l r := by
  intro B K p h hp s hs
  rcases le_total s (markAt (m*10000)) with h' | h'
  · exact hl h hp s ⟨hs.1,h'⟩
  exact hr h hp s ⟨h',hs.2⟩

def test (b : Bool) (l r n d depth : ℕ) :=
  let C := Chart.mk b (l*10000) (r*10000) d depth
  if n = 0 then C.green 0
  else decide (l ≤ n*10000 ∧ n*10000 ≤ r ∧ (if b then 1 else 2) ≤ n ∧
    (n:ℤ)%36 ∈ residues) && C.green 2

theorem checked (n d depth : ℕ) (hc : test b l r n d depth = true) : Span b l r := by
  let C := Chart.mk b (l*10000) (r*10000) d depth
  intro B K p h hp s hs
  unfold test at hc
  dsimp only at hc
  split at hc
  · have hx := Chart.green_ok h.bulk hp (C := C) (by decide : 0 ≤ 2) hc hs
    exact ⟨hx.le,fun _ => hx⟩
  obtain ⟨ha,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl,hr,hb,hn⟩ := of_decide_eq_true ha
  have hnode : Node (n:ℝ) := by
    simpa only [Int.cast_natCast] using mark_node (n := (n:ℤ)) hn
  have hlow : (if b then 1 else 2 : ℝ) ≤ n := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hb ⊢ <;> exact_mod_cast hb
  have eh : markAt (n * 10000 * 10000) = n := by
    unfold markAt
    push_cast
    ring
  have h₁ := mark_mono.mpr (Nat.mul_le_mul_right 10000 hl)
  have h₂ := mark_mono.mpr (Nat.mul_le_mul_right 10000 hr)
  rw [eh] at h₁ h₂
  have hpos := (Chart.info (C := C) (Bool.and_eq_true_iff.mp hc).1).1
  apply h.from_contact b hnode hlow (hpos.trans_le hs.1)
  intro t ht
  exact Chart.green_ok h.bulk hp (C := C) (by decide : 2 ≤ 2) hc
    ⟨(le_min h₁ hs.1).trans ht.1,ht.2.trans (max_le h₂ hs.2)⟩

end Span

end Interpolation

end PlanarLJ.Spectral
