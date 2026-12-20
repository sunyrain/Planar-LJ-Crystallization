import CapTriGeneric
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

/-- A strict supporting plane through exactly the two lifted sites.
The free coordinate r is measured perpendicular to their chord. -/
structure Edge (X : Config ℝ) (w : Pt → ℝ) (a b : Pt) : Prop where
  fst : a ∈ X
  snd : b ∈ X
  ne : a ≠ b
  support : ∃ r : ℝ, ∀ d ∈ X, d ≠ a → d ≠ b → r * turn a b d < gap w a b d

theorem Edge.symm (h : Edge X w a b) : Edge X w b a := by
  obtain ⟨r,hr⟩ := h.support
  refine ⟨h.snd,h.fst,h.ne.symm,-r,fun d hd h₁ h₂ => ?_⟩
  rw [gap_flip,turn_flip,neg_mul_neg]
  exact hr d hd h₂ h₁

theorem Regular.edge (H : Regular X w) (ha : a ∈ X) (hb : b ∈ X) (hn : a ≠ b)
    (hc : ∀ d ∈ X, d ≠ a → d ≠ b → d2 a b < d2 a d + d2 b d) :
    Edge X w a b := by
  refine ⟨ha,hb,hn,0,fun d hd h₁ h₂ => ?_⟩
  rw [zero_mul]
  exact H.strict a ha b hb d hd (clear_gap hn (hc d hd h₁ h₂))

theorem Regular.extends (H : Regular X w) : Extends X (Edge X w) :=
  fun _ ha _ hb he => H.edge ha hb he.1 he.2.2

theorem Regular.neighbor (H : Regular X w) (hn : X.Nodup) (hm : 1 < X.length)
    (a : Pt) (ha : a ∈ X) : ∃ b ∈ X, a ≠ b ∧ Edge X w a b := by
  obtain ⟨d,hd,hne⟩ := Finset.exists_mem_ne
    (show 1 < X.toFinset.card by rw [List.toFinset_card_of_nodup hn]; exact hm) a
  obtain ⟨b,hb,hmin⟩ := (X.toFinset.erase a).exists_min_image (d2 a)
    ⟨d,Finset.mem_erase.mpr ⟨hne,hd⟩⟩
  obtain ⟨hba,hb'⟩ := Finset.mem_erase.mp hb
  have hbX := List.mem_toFinset.mp hb'
  refine ⟨b,hbX,hba.symm,H.edge ha hbX hba.symm ?_⟩
  intro x hx hx₁ hx₂
  exact lt_of_le_of_lt (hmin x (Finset.mem_erase.mpr ⟨hx₁,List.mem_toFinset.mpr hx⟩))
    (lt_add_of_pos_right _ (squarePos b x hx₂.symm))

theorem Edge.line (h : Edge X w a b) (H : Regular X w) (hc : c ∈ X)
    (ht : turn a b c = 0) : projection a b c ≤ d2 a c := by
  by_cases h₁ : c = a
  · subst c
    simp [projection,d2,norm2,dot,csub]
  by_cases h₂ : c = b
  · subst c
    rw [distSymm]
    exact le_rfl
  obtain ⟨r,hr⟩ := h.support
  have hg := hr c hc h₁ h₂
  rw [ht,mul_zero] at hg
  have hd := H.weak a h.fst b h.snd c hc hg
  rw [gap_zero] at hd
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hd (squarePos _ _ h.ne))

theorem Regular.ray (H : Regular X w) (h : Edge X w a b) (h' : Edge X w a c)
    (ht : turn a b c = 0) (hp : 0 < dot (csub b a) (csub c a)) : b = c := by
  change 0 < projection a b c at hp
  by_contra hn
  have h₁ := h.line H h'.snd ht
  have h₂ := h'.line H h.snd (by rw [turn_rev,ht,neg_zero])
  rw [show projection a c b = projection a b c by unfold projection dot; ring] at h₂
  have hg := gram a b c
  rw [ht] at hg
  have hs := mul_pos hp (squarePos b c hn)
  rw [split_sq a b c] at hs
  linarith only [hs,hg,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- Two sites on opposite sides of a supporting chord have a
strictly positive oriented lifted volume. -/
theorem Edge.opposite (h : Edge X w a b) (hc : c ∈ X) (hd : d ∈ X)
    (hl : leftOf a b c) (hr : leftOf a d b) : 0 < power w a b c d := by
  obtain ⟨r,hh⟩ := h.support
  have h₁ := hh c hc (leftNeq (leftCyc (leftCyc hl))) (leftNeq (leftCyc hl)).symm
  have h₂ := hh d hd (leftNeq hr).symm (leftNeq (leftCyc hr))
  have ht : 0 < turn a b c := hl
  have ht' : turn a b d < 0 := by rw [turn_rev,neg_lt_zero]; exact hr
  apply pos_of_mul_pos_right _ (squarePos _ _ h.ne).le
  rw [← wedge]
  linarith only [mul_lt_mul_of_pos_left h₂ ht,mul_lt_mul_of_neg_left h₁ ht']

end Triangulation

end PlanarLJ.Cap
