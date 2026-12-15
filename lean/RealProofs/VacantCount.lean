import RayBarrier
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open Classical

def freeList (X : Config ℝ) (t : ℝ) (u : Bool) :=
  X.filter fun w => decide (Vacant X t u w)

theorem freeList_mem {X : Config ℝ} {t : ℝ} {u : Bool} {w : Pt} :
    w ∈ freeList X t u ↔ w ∈ X ∧ Vacant X t u w := by simp [freeList]

private theorem vacancy_cost {X : Config ℝ} {t : ℝ} (hg : Generic X t)
    (hn : X.Nodup) (w : Pt) (u : Bool) :
    total2 X (fun a b => ind (Claim X t a b w u)) + ind (Vacant X t u w) ≤ 1 := by
  by_cases hv : Vacant X t u w
  · have h0 : total2 X (fun a b => ind (Claim X t a b w u)) = 0 := by
      rw [← sum_zero X]
      apply vsumCongr
      intro a ha
      rw [← sum_zero X]
      apply vsumCongr
      intro b hb
      exact if_neg (hv a ha b hb)
    rw [h0,ind,if_pos hv,zero_add]
  · rw [show (ind (Vacant X t u w):ℝ) = 0 by exact if_neg hv, add_zero]
    exact doubleUnique hn _ (fun _ ha _ hb _ hc _ hd f g => claimUnique hg ha hb hc hd f g)

private theorem claim_cost {X : Config ℝ} {t : ℝ} (hg : Generic X t)
    (hn : X.Nodup) (w : Pt) :
    total2 X (fun a b => claimCount X t a b w) +
      ind (Vacant X t true w) + ind (Vacant X t false w) ≤ 2 := by
  have h1 := vacancy_cost hg hn w true
  have h2 := vacancy_cost hg hn w false
  unfold total2 claimCount at *
  simp only [sum_add]
  linarith only [h1,h2]

private theorem free_count (X : Config ℝ) (t : ℝ) (u : Bool) :
    vsum X (fun w => (ind (Vacant X t u w):ℝ)) = (freeList X t u).length := by
  unfold ind freeList
  rw [sumFiltered X (fun _ => (1:ℝ)) (Vacant X t u),sumConst,natR_real,mul_one]

theorem sweep_deficit {X : Config ℝ} {t : ℝ} (hg : Generic X t) (hn : X.Nodup) :
    vsum X (degreeRight X t) + (freeList X t true).length + (freeList X t false).length ≤
      3*(X.length:ℝ) := by
  have h1 := sumCompare X (degreeRight X t)
    (fun a => 1 + vsum X (fun w => vsum X (fun b => claimCount X t a b w)))
    (fun a _ => oneVertex hg hn a)
  have h2 := sumCompare X _ (fun _ => (2:ℝ)) (fun w _ => claim_cost hg hn w)
  rw [sum_add,sumConst,natR_real,sum_switch] at h1
  rw [sum_add,sum_add,free_count,free_count,sumConst,natR_real] at h2
  unfold total2 at h2
  linarith only [h1,h2]

theorem graph_deficit {X : Config ℝ} {t : ℝ} (hg : Generic X t) (hn : X.Nodup) :
    2*((freeList X t true).length + ((freeList X t false).length:ℝ)) ≤
      6*(X.length:ℝ) - total2 X (edgeWeight X) := by
  have he : total2 X (edgeWeight X) =
      total2 X (fun a b => ind (Out X t a b) + ind (Out X t b a)) :=
    vsumCongr X (fun _ ha => vsumCongr X (fun _ hb => orientEdge hg ha hb))
  have hh := sum_switch X X (fun a b => (ind (Out X t a b):ℝ))
  have hu := sweep_deficit hg hn
  rw [he]
  unfold total2
  simp only [sum_add]
  unfold degreeRight at hu
  linarith only [hu,hh]

theorem loose_sep {X : Config ℝ} (hs : Sep (855/1000) X) : Loose X := by
  intro x hx y hy hne
  linarith only [hs.2 x hx y hy hne]

/-- This retains the positive quadratic form and the full reserve. -/
theorem vacant_energy {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {X : Config ℝ} {t : ℝ} (hg : Generic X t) (hs : Sep (855/1000) X) :
    445/1000*((freeList X t true).length + ((freeList X t false).length:ℝ)) +
      total2 X K.K/2 + 16*total2 X (reserve Real.sqrt X) ≤
      energy B X - (X.length:ℝ)*eStar B := by
  have h := reducedDefectBound realField K hs.1 (loose_sep hs)
  rw [natR_real,Dcost] at h
  linarith only [h,graph_deficit hg hs.1]

theorem vacancy_lower {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {X : Config ℝ} {t : ℝ} (hg : Generic X t) (hs : Sep (855/1000) X) :
    445/1000*((freeList X t true).length + ((freeList X t false).length:ℝ)) ≤
      energy B X - (X.length:ℝ)*eStar B := by
  have h4 : 0 ≤ total2 X (reserve Real.sqrt X) := by
    rw [← sum_zero X]
    apply sumCompare
    intro x _
    rw [← sum_zero X]
    exact sumCompare X _ _ (fun y _ => reservePos Real.sqrt X x y)
  linarith only [vacant_energy K hg hs, K.positive X hs.1,h4]

end PlanarLJ.RealCheck
