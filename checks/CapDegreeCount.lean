import CapDegreeAngle
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Classical

variable {X : Config ℝ} {x y : Pt} {t u : Triple}

namespace Degree

/-- Two other corners in positive order, starting just after x. -/
def pair (x : Pt) (t : Triple) : Pt × Pt :=
  if x = t.1 then t.2 else if x = t.2.1 then (t.2.2,t.1) else (t.1,t.2.1)

private def order (x y z : Pt) : Triple :=
  if lex x y ∧ lex x z then (x,y,z)
  else if lex y z ∧ lex y x then (y,z,x) else (z,x,y)

private theorem asymm (h : lex x y) : ¬ lex y x := by
  unfold lex at *
  grind

private theorem rotate (ht : t ∈ triples X) (hx : x ∈ corners t) :
    GoodTriple X x (pair x t).1 (pair x t).2 ∧
    order x (pair x t).1 (pair x t).2 = t := by
  obtain ⟨hg,ha,hb⟩ := mem_triples.mp ht
  have h₁ := (leftNeq hg.2.2.2.1).symm
  have h₂ := leftNeq (leftCyc (leftCyc hg.2.2.2.1))
  have h₃ := (leftNeq (leftCyc hg.2.2.2.1)).symm
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · simpa [pair,order,ha,hb] using hg
  · simpa [pair,order,h₁,asymm ha,asymm hb] using goodCyc hg
  simpa [pair,order,h₂,h₃,ha,hb,asymm hb] using goodCyc (goodCyc hg)

theorem next_injective (hw : Wide X) (ht : t ∈ triples X) (hx : x ∈ corners t)
    (hu : u ∈ triples X) (hy : x ∈ corners u)
    (he : (pair x t).1 = (pair x u).1) : t = u := by
  obtain ⟨hg,ha⟩ := rotate ht hx
  obtain ⟨hk,hb⟩ := rotate hu hy
  rw [he] at hg ha
  rw [extension hw hg hk] at ha
  exact ha.symm.trans hb

theorem next_or_prev (ht : t ∈ triples X) (hx : x ∈ corners t)
    (hy : y ∈ corners t) (hne : x ≠ y) : (pair x t).1 = y ∨ (pair y t).1 = x := by
  have ho := (mem_triples.mp ht).1.2.2.2.1
  have h₁ := (leftNeq ho).symm
  have h₂ := leftNeq (leftCyc (leftCyc ho))
  have h₃ := (leftNeq (leftCyc ho)).symm
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | simp [pair,h₁,h₂,h₃]

theorem gap (hw : Wide X) (ht : t ∈ triples X) (hx : x ∈ corners t)
    (hu : u ∈ triples X) (hy : x ∈ corners u) (hne : t ≠ u) :
    Real.cos ((ray x (pair x t).1).arg - (ray x (pair x u).1).arg) < 0.595 :=
  cosine hw (rotate ht hx).1 (rotate hu hy).1 fun he =>
    hne (next_injective hw ht hx hu hy he)

end Degree

/-- The six-face bound holds before the separation edits. -/
theorem triple_degree (hw : Wide X) (x : Pt) :
    ((triples X).filter (fun t => x ∈ corners t)).card ≤ 6 := by
  apply Degree.six _ (fun t => Degree.ray x (Degree.pair x t).1)
  intro t ht u hu hne
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ht
  obtain ⟨hc,hd⟩ := Finset.mem_filter.mp hu
  exact Degree.gap hw ha hb hc hd hne

/-- Each undirected edge occurs at most once in each direction. -/
theorem triple_edge (hw : Wide X) (hne : x ≠ y) :
    ((triples X).filter (fun t => x ∈ corners t ∧ y ∈ corners t)).card ≤ 2 := by
  apply le_trans _ (Finset.card_range 2).le
  apply Finset.card_le_card_of_injOn (fun t => if (Degree.pair x t).1 = y then 0 else 1)
  · intro t _
    rw [Finset.mem_coe,Finset.mem_range]
    change (if (Degree.pair x t).1 = y then 0 else 1) < (2:ℕ)
    split <;> decide
  intro t ht u hu he
  obtain ⟨ha,hb,hc⟩ := Finset.mem_filter.mp ht
  obtain ⟨hd,hf,hg⟩ := Finset.mem_filter.mp hu
  by_cases hi : (Degree.pair x t).1 = y
  · have hj : (Degree.pair x u).1 = y := by
      by_contra hn
      simp [hi,hn] at he
    exact Degree.next_injective hw ha hb hd hf (hi.trans hj.symm)
  have hj : (Degree.pair x u).1 ≠ y := by
    intro hn
    simp [hi,hn] at he
  exact Degree.next_injective hw ha hc hd hg
    (((Degree.next_or_prev ha hb hc hne).resolve_left hi).trans
      ((Degree.next_or_prev hd hf hg hne).resolve_left hj).symm)

end PlanarLJ.Cap
