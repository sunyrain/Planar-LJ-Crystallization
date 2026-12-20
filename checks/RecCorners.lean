import RecCount
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

open Layout.Placement
variable {S : Finset Pt}

def nearPair (P : Poly) (T H : ℝ) (q : Pt × Pt) (x : Pt) :=
  q.2 ≠ q.1 ∧ |dot x q.1-T*P.c q.1| ≤ H ∧ |dot x q.2-T*P.c q.2| ≤ H

def width (H : ℝ) (q : Pt × Pt) :=
  max H ((2*H)/|cross q.1 q.2|)

def cornersCost (P : Poly) (H : ℝ) :=
  ∑ q ∈ P.F ×ˢ P.F, 576 * (width H q)^2

private theorem opposite {v w : Pt} (hv : unit v) (hw : unit w)
    (hne : w ≠ v) (hc : cross v w = 0) : dot v w = -1 := by
  have h : dot v w^2 + cross v w^2 = norm2 v * norm2 w := by
    unfold norm2 dot cross; ring
  rw [show norm2 v = 1 from hv,show norm2 w = 1 from hw,hc] at h
  by_contra! hh
  have he : dot v w = 1 := by
    have hz : (dot v w - 1)*(dot v w + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hz with he|he
    · linarith
    · exact (hh (by linarith)).elim
  apply hne
  unfold unit norm2 dot at hv hw
  unfold dot at he
  ext <;> nlinarith [sq_nonneg (w.1-v.1),sq_nonneg (w.2-v.2)]

theorem corners_bound (hb : B.correct) (hs : onGrid B S)
    {H : ℝ} (hh : 1 ≤ H) (ht : H < T*P.r) {q : Pt × Pt}
    (hq : q ∈ P.F ×ˢ P.F) (h : ∀ x ∈ S, nearPair P T H q x) :
    (S.card:ℝ) ≤ 576 * (width H q)^2 := by
  obtain ⟨hn,hw⟩ := Finset.mem_product.mp hq
  have hv := P.normal _ hn
  apply rectangle_count hb hs hv (T*P.c q.1)
    ((T*P.c q.2 - T*P.c q.1 * dot q.1 q.2)/cross q.1 q.2) (hh.trans (le_max_left _ _))
  intro x hx
  obtain ⟨hne,hv',hw'⟩ := h x hx
  refine ⟨hv'.trans (le_max_left _ _),?_⟩
  have hf := frame_change hv q.2 x
  by_cases hc : cross q.1 q.2 = 0
  · rw [hc,opposite hv (P.normal _ hw) hne hc] at hf
    have hp : 0 ≤ T :=
      le_of_not_gt fun ht' => by linarith only [ht,hh,mul_neg_of_neg_of_pos ht' P.hr]
    linarith only [(abs_le.mp hv').1,(abs_le.mp hw').1,hf,ht,
      mul_le_mul_of_nonneg_left (P.price _ hn).1 hp,mul_le_mul_of_nonneg_left (P.price _ hw).1 hp]
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀ (abs_pos.mpr hc)).mpr
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hc]
  have hu : |dot q.1 q.2| ≤ 1 := by
    simpa [show norm2 q.1 = 1 from hv] using unit_dot (P.normal _ hw) q.1
  have hprod := mul_le_mul hv' hu (abs_nonneg _) (by linarith)
  rw [← abs_mul] at hprod
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hprod,abs_le.mp hw',hf]

theorem corners_total (hb : B.correct) (hs : onGrid B S)
    {H : ℝ} (hh : 1 ≤ H) (ht : H < T*P.r)
    (h : ∀ x ∈ S, ∃ q ∈ P.F ×ˢ P.F, nearPair P T H q x) :
    (S.card:ℝ) ≤ cornersCost P H := by
  apply (cover_card (nearPair P T H) h).trans
  apply Finset.sum_le_sum
  intro q hq
  exact corners_bound hb (fun x hx => hs x (Finset.mem_filter.mp hx).1)
    hh ht hq (fun _ hx => (Finset.mem_filter.mp hx).2)
end PlanarLJ.Recovery
