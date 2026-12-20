import CapTriLine
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

private abbrev Neighbors (X : Config ℝ) (w : Pt → ℝ) (a : Pt) :=
  {b // Edge X w a b}

private theorem finite_neighbors (X : Config ℝ) (w : Pt → ℝ) (a : Pt) :
    Finite (Neighbors X w a) :=
  (show Set.Finite {b | Edge X w a b} from X.finite_toSet.subset (fun _ h => h.snd)).to_subtype

private theorem predecessor (H : Regular X w) (h : Edge X w a c)
    (hl : ¬NoRight X a c) : ∃ b, Facet X w a b c := by
  have ht : ∃ b ∈ X, leftOf c a b := by
    unfold NoRight at hl
    push_neg at hl
    obtain ⟨b,hb,hp⟩ := hl
    exact ⟨b,hb,leftCyc (leftCyc hp)⟩
  obtain ⟨b,hb⟩ := h.symm.face H ht
  exact ⟨b,hb.rot⟩

/-- A missing left triangle forces a missing right triangle at the same
site. Otherwise the injective predecessor map would skip a neighbor. -/
theorem NoLeft.partner (h : NoLeft X a b) (H : Regular X w) (he : Edge X w a b) :
    ∃ c, Edge X w a c ∧ NoRight X a c := by
  by_contra! hn
  letI := finite_neighbors X w a
  have hp (x : Neighbors X w a) : ∃ y : Neighbors X w a, Facet X w a y.val x.val := by
    obtain ⟨y,hy⟩ := predecessor H x.property (hn _ x.property)
    exact ⟨⟨y,hy.edge⟩,hy⟩
  choose f hf using hp
  have hi : Function.Injective f := by
    intro x y hxy
    have hx := hf x
    rw [hxy] at hx
    exact Subtype.ext (hx.unique (hf y))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨b,he⟩
  have hy := hf x
  rw [hx] at hy
  exact h _ x.property.snd hy.ccw

theorem NoLeft.outer (h : NoLeft X a b) (H : Regular X w) (he : Edge X w a b) :
    ∃ c, Outer X w a b c := by
  obtain ⟨c,hc,hr⟩ := h.partner H he
  by_cases heq : b = c
  · subst c
    by_cases hh : ∀ d ∈ X, Edge X w a d → d = b
    · exact ⟨b,he,he,fun d hd => ⟨h d hd,hr d hd⟩,fun _ => hh⟩
    push_neg at hh
    obtain ⟨d,hd,he',hne⟩ := hh
    have ht : turn a b d = 0 := le_antisymm (not_lt.mp (h d hd)) (by
      change 0 ≤ turn a b d
      rw [turn_rev,neg_nonneg]
      exact not_lt.mp (hr d hd))
    have h' := h.flip H he he' ht (Ne.symm hne)
    exact ⟨d,he,he',fun x hx => ⟨h x hx,h' x hx⟩,fun hh' => (hne hh'.symm).elim⟩
  exact ⟨c,he,hc,fun d hd => ⟨h d hd,hr d hd⟩,fun hh => (heq hh).elim⟩

private theorem unique_front (H : Regular X w)
    (h : Facet X w a b c ∨ Outer X w a b c)
    (h' : Facet X w a b d ∨ Outer X w a b d) : c = d := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.unique h'
  · exact (h'.noLeft c h.thd h.ccw).elim
  · exact (h.noLeft d h'.thd h'.ccw).elim
  exact h.unique_last h' H

private theorem unique_back (H : Regular X w)
    (h : Facet X w a b d ∨ Outer X w a b d)
    (h' : Facet X w a c d ∨ Outer X w a c d) : b = c := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.rot.rot.unique h'.rot.rot
  · exact (h'.noRight b h.snd h.ccw).elim
  · exact (h.noRight c h'.snd h'.ccw).elim
  exact h.unique_first h' H

theorem front (H : Regular X w) (h : Edge X w a b) :
    ∃! c, Facet X w a b c ∨ Outer X w a b c := by
  by_cases ht : ∃ c ∈ X, leftOf a b c
  · obtain ⟨c,hc⟩ := h.face H ht
    exact ⟨c,Or.inl hc,fun _ h' => unique_front H h' (Or.inl hc)⟩
  have hh : NoLeft X a b := fun d hd hd' => ht ⟨d,hd,hd'⟩
  obtain ⟨c,hc⟩ := hh.outer H h
  exact ⟨c,Or.inr hc,fun _ h' => unique_front H h' (Or.inr hc)⟩

/-- The same local bijection counts incoming and outgoing darts.
This handles the fully collinear sample without a perturbation. -/
theorem back (H : Regular X w) (h : Edge X w a c) :
    ∃! b, Facet X w a b c ∨ Outer X w a b c := by
  letI := finite_neighbors X w a
  have hp (x : Neighbors X w a) : ∃ y : Neighbors X w a,
      Facet X w a x.val y.val ∨ Outer X w a x.val y.val := by
    obtain ⟨y,hy⟩ := (front H x.property).exists
    have hh : Edge X w a y := hy.elim (fun ht => ht.rot.rot.edge.symm) (fun ht => ht.last)
    exact ⟨⟨y,hh⟩,hy⟩
  choose f hf using hp
  have hi : Function.Injective f := by
    intro x y hxy
    have hx := hf x
    rw [hxy] at hx
    exact Subtype.ext (unique_back H hx (hf y))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨c,h⟩
  have hy := hf x
  rw [hx] at hy
  exact ⟨x.val,hy,fun _ h' => unique_back H h' hy⟩

end Triangulation

end PlanarLJ.Cap
