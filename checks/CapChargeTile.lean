import CapChargeBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


namespace Charge

variable {a b c : Pt} {f : Pt → ℝ} {δ : ℝ} {X : Config ℝ}

def earned (f : Pt → ℝ) (s : Sector) := f s.x * bill s
def budget (f : Pt → ℝ) (δ : ℝ) (g : Piece) := g.mass * (f g.rep + δ)

structure Weights (f : Pt → ℝ) (δ : ℝ) : Prop where
  test : ∀ x, 0 ≤ f x
  error : 0 ≤ δ
  close : ∀ a b, len a b ≤ 42/10 → f b ≤ f a + δ

private theorem compare {x t : ℝ} (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    x * t ≤ t * (x+δ) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) ht

private theorem one (hf : Weights f δ)
    (ha : 21/10 ≤ len a b) (hc : 21/10 ≤ len c a) :
    earned f (corner a b c) ≤ budget f δ (alone a b c) := by
  apply (compare (x := f a) hf.error (bill_range a b c).1).trans
  exact mul_le_mul_of_nonneg_right (single ha hc) (add_nonneg (hf.test a) hf.error)

private theorem two (hf : Weights f δ) (h : leftOf a b c) (ha : len a b ≤ 21/10)
    (hb : 21/10 ≤ len b c) (hc : 21/10 ≤ len c a) :
    earned f (corner a b c) + earned f (corner b c a) ≤ budget f δ (joined a b c) := by
  have h₁ := compare (x := f a) hf.error (bill_range a b c).1
  have h₂ := mul_le_mul_of_nonneg_right (hf.close a b (by linarith only [ha])) (bill_range b c a).1
  have h₃ := mul_le_mul_of_nonneg_right (pair h ha hb hc) (add_nonneg (hf.test a) hf.error)
  change f a * bill (corner a b c) + f b * bill (corner b c a) ≤
    (joined a b c).mass * (f a + δ)
  linarith only [h₁,h₂,h₃]

private theorem three (hf : Weights f δ) (h : leftOf a b c) (hs : (whole a b c).Shape) :
    earned f (corner a b c) + earned f (corner b c a) + earned f (corner c a b) ≤
      budget f δ (whole a b c) := by
  have h₁ := compare (x := f a) hf.error (bill_range a b c).1
  have h₂ := mul_le_mul_of_nonneg_right (hf.close a b hs.2.2.2.1) (bill_range b c a).1
  have h₃ := mul_le_mul_of_nonneg_right
    (hf.close a c (by rw [len_symm]; exact hs.2.2.2.2.1)) (bill_range c a b).1
  have h₄ := mul_le_mul_of_nonneg_right (full h) (add_nonneg (hf.test a) hf.error)
  change f a * bill (corner a b c) + f b * bill (corner b c a) +
    f c * bill (corner c a b) ≤ (whole a b c).mass * (f a + δ)
  linarith only [h₁,h₂,h₃,h₄]

private theorem triangle (hf : Weights f δ) (h : Delaunay X a b c) :
    earned f (corner a b c) + earned f (corner b c a) + earned f (corner c a b) ≤
      ((splitFace a b c).map (budget f δ)).sum := by
  have hh : splitFace a b c = [whole a b c] →
      earned f (corner a b c) + earned f (corner b c a) + earned f (corner c a b) ≤
        ((splitFace a b c).map (budget f δ)).sum := by
    intro he
    have hs := (split_sound h).shape (whole a b c) (by rw [he]; exact List.mem_cons_self)
    rw [he,List.map_singleton,List.sum_singleton]
    exact three hf h.ccw hs
  by_cases ha : len a b < 21/10
  · by_cases hm : len b c < 21/10 ∨ len c a < 21/10
    · exact hh (by simp [splitFace,ha,hm])
    rw [splitFace,if_pos ha,if_neg hm]
    have h₁ := le_of_not_gt (not_or.mp hm).1
    have h₂ := le_of_not_gt (not_or.mp hm).2
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact add_le_add (two hf h.ccw ha.le h₁ h₂) (one hf h₂ h₁)
  by_cases hb : len b c < 21/10
  · by_cases hc : len c a < 21/10
    · exact hh (by simp [splitFace,ha,hb,hc])
    simp only [splitFace,if_neg ha,if_pos hb,if_neg hc,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h₁ := two hf (leftCyc h.ccw) hb.le (le_of_not_gt hc) (le_of_not_gt ha)
    have h₂ := one hf (le_of_not_gt ha) (le_of_not_gt hc)
    linarith only [h₁,h₂]
  by_cases hc : len c a < 21/10
  · simp only [splitFace,if_neg ha,if_neg hb,if_pos hc,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h₁ := two hf (leftCyc (leftCyc h.ccw)) hc.le (le_of_not_gt ha) (le_of_not_gt hb)
    have h₂ := one hf (le_of_not_gt hb) (le_of_not_gt ha)
    linarith only [h₁,h₂]
  simp only [splitFace,if_neg ha,if_neg hb,if_neg hc,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
  exact add_le_add (one hf (le_of_not_gt ha) (le_of_not_gt hc))
    (add_le_add (one hf (le_of_not_gt hb) (le_of_not_gt ha))
      (one hf (le_of_not_gt hc) (le_of_not_gt hb)))

theorem tile (hf : Weights f δ) {t : Tile} (h : t.EmptyCircle X) :
    (t.sectors.map (earned f)).sum ≤ (t.pieces.map (budget f δ)).sum := by
  cases t with
  | triangle a b c =>
    simpa only [Tile.sectors,Tile.pieces,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,add_assoc,corner] using triangle hf h
  | rim a b c =>
    have hh : (2-ratio a b c) ∈ Set.Icc (0:ℝ) 2 := by
      constructor <;> linarith only [(ratio_bounds a b c).1,(ratio_bounds a b c).2]
    rw [Tile.sectors,Tile.pieces,List.map_singleton,List.map_singleton,
      List.sum_singleton,List.sum_singleton]
    apply (compare (x := f a) hf.error (range ⟨a,b,c,2-ratio a b c⟩ hh).1).trans
    exact mul_le_mul_of_nonneg_right (rim a b c) (add_nonneg (hf.test a) hf.error)

end Charge

end PlanarLJ.Cap.Count
