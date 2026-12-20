import CapProof
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Classical

abbrev Triple := Pt × Pt × Pt

def corners (t : Triple) : Finset Pt := {t.1,t.2.1,t.2.2}

/-- The orientation and initial vertex agree with the witnesses defining
the label. Using a finite set discards repetitions in the input list. -/
def triples (X : Config ℝ) : Finset Triple :=
  (X.toFinset ×ˢ (X.toFinset ×ˢ X.toFinset)).filter fun t =>
    GoodTriple X t.1 t.2.1 t.2.2 ∧ lex t.1 t.2.1 ∧ lex t.1 t.2.2

variable {X : Config ℝ} {t : Triple}

@[simp]
theorem mem_triples : t ∈ triples X ↔
    GoodTriple X t.1 t.2.1 t.2.2 ∧ lex t.1 t.2.1 ∧ lex t.1 t.2.2 := by
  rw [triples,Finset.mem_filter,Finset.mem_product,Finset.mem_product]
  simp only [List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h⟩⟩

theorem triple_corners (ht : t ∈ triples X) :
    (corners t).card = 3 ∧ corners t ⊆ X.toFinset := by
  obtain ⟨⟨ha,hb,hc,ho,_⟩,_⟩ := mem_triples.mp ht
  have h₁ := leftNeq ho
  have h₂ := leftNeq (leftCyc ho)
  have h₃ := (leftNeq (leftCyc (leftCyc ho))).symm
  constructor
  · simp [corners,h₁,h₂,h₃]
  intro x hx
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
  rw [List.mem_toFinset]
  rcases hx with rfl|rfl|rfl <;> assumption

end PlanarLJ.Cap
