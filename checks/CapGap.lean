import CapDouble
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : Config ℝ} {n : ℕ}

theorem site_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) (hn : 3 ≤ n)
    {x : Pt} (hp : x ∈ X) : vsum X (pair B x) ≤ -2 := by
  obtain ⟨Y,hY⟩ := permSite hp
  have hy : admissible (n-1) Y := by
    have hy := permLen hY
    rw [hx.2] at hy
    exact ⟨(List.nodup_cons.mp (hY.nodup hx.1)).2,by omega⟩
  have ht := double_binding hb hm (by omega : 0 < n-1) (by decide : 0 < 1) (by omega)
  rw [show n-1+1 = n by omega,minimumOne (hm 1)] at ht
  linarith only [he,deleteSite B hY,ht,(hm _).2 Y hy]

/-- Combining the two-contact competitor and the circular packing estimate
sharpens separation for fixed particle count, without a deletion-stability
assumption for the excess. -/
theorem ground_separation (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (8397/10000:ℝ)^2 < d2 x y := by
  intro x hxx y hyy hne
  obtain ⟨s,_,hsep,a,ha,b,hb',hab,he'⟩ := closest realField hx.1 hxx hyy hne
  by_contra! hn
  have hv := parameter_at_distance hb hab (by norm_num : (0:ℝ) ≤ 3026/1000)
    (s:=8397/10000) (by norm_num) (by linarith [hsep.2 x hxx y hyy hne])
  by_cases h : 3 ≤ n
  · have hlo := interaction_floor hsep ha hb' hab he' (by norm_num) hv
    rw [forceBalance (hm n) hx he ha _] at hlo
    linarith only [hlo,site_binding hb hm hx he h ha]
  have hl := memberUpper X (pair B a) (-1) (fun z _ => pairLower B a z) b hb'
  rw [natR_real,hx.2,pairCoeff] at hl
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
  nlinarith only [hl,hv,sq_nonneg (coeff B a b - 3),hn',siteNonpos B hb (hm n) hx he a ha]

theorem ground_wide (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) : Wide X := by
  intro x hx' y hy hn
  linarith only [ground_separation hb hm hx he x hx' y hy hn]

end PlanarLJ.Cap
