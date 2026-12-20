import CapTriRim
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

theorem NoLeft.flat (hb : NoLeft X a b) (hc : NoLeft X a c)
    (h₁ : b ∈ X) (h₂ : c ∈ X) : turn a b c = 0 := by
  apply le_antisymm (not_lt.mp (hb c h₂))
  change 0 ≤ turn a b c
  rw [turn_rev,neg_nonneg]
  exact not_lt.mp (hc b h₁)

theorem NoRight.flat (hb : NoRight X a b) (hc : NoRight X a c)
    (h₁ : b ∈ X) (h₂ : c ∈ X) : turn a b c = 0 := by
  apply le_antisymm (not_lt.mp (hc b h₁))
  change 0 ≤ turn a b c
  rw [turn_rev,neg_nonneg]
  exact not_lt.mp (hb c h₂)

theorem Regular.opposed (H : Regular X w) (hb : Edge X w a b) (hc : Edge X w a c)
    (ht : turn a b c = 0) (hne : b ≠ c) : projection a b c < 0 := by
  rcases lt_trichotomy (projection a b c) 0 with hn|he|hp
  · exact hn
  · linarith only [mul_pos (squarePos a b hb.ne) (squarePos a c hc.ne),
      show d2 a b*d2 a c = 0 by rw [gram,he,ht]; norm_num]
  exact (hne (H.ray hb hc ht hp)).elim

theorem cross_proj (a b c d : Pt) :
    d2 a b * turn a c d =
      projection a b c * turn a b d - turn a b c * projection a b d := by
  simp only [d2,turn,cross,projection,dot,csub,norm2]
  ring

theorem dot_proj (a b c d : Pt) :
    d2 a b * projection a c d =
      projection a b c * projection a b d + turn a b c * turn a b d := by
  simp only [d2,turn,cross,projection,dot,csub,norm2]
  ring

theorem NoLeft.flip (h : NoLeft X a b) (H : Regular X w)
    (hb : Edge X w a b) (hc : Edge X w a c) (ht : turn a b c = 0)
    (hne : b ≠ c) : NoRight X a c := by
  intro d hd h₁
  have hp := H.opposed hb hc ht hne
  have h₀ : turn a b d ≤ 0 := not_lt.mp (h d hd)
  have hx : 0 ≤ turn a c d := by
    apply nonneg_of_mul_nonneg_right _ (squarePos a b hb.ne)
    rw [cross_proj a b c d,ht,zero_mul,sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos hp.le h₀
  rw [turn_rev] at hx
  exact (not_lt_of_ge (neg_nonneg.mp hx)) h₁

theorem NoRight.flip (h : NoRight X a b) (H : Regular X w)
    (hb : Edge X w a b) (hc : Edge X w a c) (ht : turn a b c = 0)
    (hne : b ≠ c) : NoLeft X a c := by
  intro d hd h₁
  have hp := H.opposed hb hc ht hne
  have h₀ : 0 ≤ turn a b d := by
    rw [turn_rev,neg_nonneg]
    exact not_lt.mp (h d hd)
  have hx : turn a c d ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (squarePos a b hb.ne)
    rw [cross_proj a b c d,ht,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hp.le h₀
  exact not_lt_of_ge hx h₁

/-- There are at most two adjacent sites on a line through a fixed site. -/
theorem Regular.other (H : Regular X w) (hb : Edge X w a b) (hc : Edge X w a c)
    (hd : Edge X w a d) (h₁ : turn a b c = 0) (h₂ : turn a b d = 0)
    (h₃ : b ≠ c) (h₄ : b ≠ d) : c = d := by
  apply H.ray hc hd
  · apply (mul_eq_zero.mp _).resolve_left (squarePos a b hb.ne).ne'
    rw [cross_proj a b c d,h₁,h₂]
    ring
  change 0 < projection a c d
  apply pos_of_mul_pos_right _ (squarePos a b hb.ne).le
  rw [dot_proj a b c d,h₁,zero_mul,add_zero]
  exact mul_pos_of_neg_of_neg (H.opposed hb hc h₁ h₃) (H.opposed hb hd h₂ h₄)

theorem Outer.unique_last (h : Outer X w a b c) (h' : Outer X w a b d)
    (H : Regular X w) : c = d := by
  by_cases h₁ : b = c
  · exact h₁.symm.trans (h.alone h₁ d h'.last.snd h'.last).symm
  by_cases h₂ : b = d
  · exact (h'.alone h₂ c h.last.snd h.last).trans h₂
  by_contra hn
  have he := h.noRight.flat h'.noRight h.last.snd h'.last.snd
  have hd := h.noRight.flip H h.last h'.last he hn
  have hc := h'.noRight.flip H h'.last h.last (by rw [turn_rev,he,neg_zero]) (Ne.symm hn)
  exact hn (H.other h.first h.last h'.last (h.noLeft.flat hc h.first.snd h.last.snd)
    (h.noLeft.flat hd h.first.snd h'.last.snd) h₁ h₂)

theorem Outer.unique_first (h : Outer X w a b d) (h' : Outer X w a c d)
    (H : Regular X w) : b = c := by
  by_cases h₁ : b = d
  · exact (h.alone h₁ c h'.first.snd h'.first).symm
  by_cases h₂ : c = d
  · exact h'.alone h₂ b h.first.snd h.first
  by_contra hn
  have he := h.noLeft.flat h'.noLeft h.first.snd h'.first.snd
  have hc := h.noLeft.flip H h.first h'.first he hn
  have hb := h'.noLeft.flip H h'.first h.first (by rw [turn_rev,he,neg_zero]) (Ne.symm hn)
  exact hn (H.other h.last h.first h'.first (h.noRight.flat hb h.last.snd h.first.snd)
    (h.noRight.flat hc h.last.snd h'.first.snd) (Ne.symm h₁) (Ne.symm h₂))

end Triangulation

end PlanarLJ.Cap
