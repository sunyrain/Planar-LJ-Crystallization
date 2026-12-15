import RectangleLower
import SlopeTail
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open MeasureTheory Set Filter Topology

theorem unit_perp {ν : Pt} (hu : unit ν) : unit (perp ν) := by
  simp only [unit,norm2,dot,perp] at *
  linarith

private theorem swap_mem (ν x : Pt) {p : ℝ} (hp : 0 < p) :
    x ∈ rectSet (perp ν) (1/p) ↔ p • x ∈ rectSet ν p := by
  have ha : dot (p • x) ν = p*dot x ν := by simp [dot]; ring
  have hb : dot (p • x) (perp ν) = p*dot x (perp ν) := by simp [dot]; ring
  have hc : dot x (perp (perp ν)) = -dot x ν := by simp [perp,dot]; ring
  simp only [rectSet,mem_setOf_eq,ha,hb,hc,abs_neg,abs_mul,abs_of_pos hp]
  have h1 : |dot x ν| ≤ 1/p/2 ↔ p*|dot x ν| ≤ 1/2 := by
    rw [div_right_comm,le_div_iff₀ hp,mul_comm p]
  have h2 : |dot x (perp ν)| ≤ 1/2 ↔ p*|dot x (perp ν)| ≤ p/2 := by
    rw [← mul_le_mul_iff_right₀ hp, mul_one_div]
  rw [h1,h2,and_comm]

theorem swap_error (ν : Pt) {p : ℝ} (hp : 0 < p) (T : ℝ) (X : Config ℝ) :
    (∫ x, rectErr (perp ν) (1/p) (p*T) X x) =
      (p^2)⁻¹ * (∫ x, rectErr ν p T X x) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have he : rectErr (perp ν) (1/p) (p*T) X = fun x => rectErr ν p T X (p • x) := by
    funext x
    have hs : scale (p*T) x = scale T (p • x) := by ext <;> simp [scale] <;> ring
    unfold rectErr
    rw [hs]
    by_cases h : x ∈ rectSet (perp ν) (1/p)
    · rw [indicator_of_mem h, indicator_of_mem ((swap_mem ν x hp).mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (swap_mem ν x hp).mpr h)]
  rw [he,Measure.integral_comp_smul_of_nonneg volume (rectErr ν p T X) p (hR:=hp.le)]
  simp [Pt,Module.finrank_prod]

/-- The same normalisation works for short and long rectangles. -/
theorem rectangle_two_sides {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {X : Config ℝ} {T p : ℝ} (hu : unit ν) (hs : Sep (855/1000) X)
    (hT : 0 < T) (hp : 0 < p) :
    (89/131)*(p-∫ x, rectErr ν p T X x) ≤ (energy B X-X.length*eStar B)/T ∧
    (89/131)*(1-(∫ x, rectErr ν p T X x)/p) ≤ (energy B X-X.length*eStar B)/T := by
  refine ⟨finite_rectangle K hu hs hT hp,?_⟩
  have h := finite_rectangle K (unit_perp hu) hs (mul_pos hp hT) (one_div_pos.mpr hp)
  rw [swap_error ν hp] at h
  field_simp at h ⊢
  linarith

theorem rectangle_limit {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {p : ℝ} {Y : Samples} (hu : unit ν) (hp : 0 < p) (hy : RectLimit ν p Y)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ T in atTop, (89/131)*max p 1 ≤ excessPerLength B Y T+d := by
  obtain ⟨⟨_,hsep⟩,hl⟩ := hy
  change Tendsto (fun T => ∫ x, rectErr ν p T (Y T) x) atTop (𝓝 0) at hl
  filter_upwards [hsep,eventually_gt_atTop (0:ℝ),
    hl.eventually (gt_mem_nhds hd), hl.eventually (gt_mem_nhds (mul_pos hd hp))] with T hT ht h₁ h₂
  change (∫ x, rectErr ν p T (Y T) x) < d at h₁
  change (∫ x, rectErr ν p T (Y T) x) < d*p at h₂
  obtain ⟨h3,h4⟩ := rectangle_two_sides K hu hT.1 ht hp
  unfold excessPerLength
  rcases le_total 1 p with h|h
  · rw [max_eq_left h]
    linarith
  · rw [max_eq_right h]
    linarith only [h4, (div_lt_iff₀ hp).mpr h₂,hd]

/-- The entire real rectangle lower-bound hypothesis follows from the
same finite comparison kernel as in the archived bulk argument. -/
theorem rectangle_lower {B : Bulk ℝ} (K : Comparison B Real.sqrt) : RectangleLower15 B := by
  intro ν hu p hp Y hy d hd
  filter_upwards [rectangle_limit K hu hp hy (show 0 < d/6 by positivity)] with T h
  linarith [le_max_left p 1,le_max_right p 1]

theorem rectangle_comparison {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (recovery : RectangleRecovery18 B c) : RectangleComparison c :=
  rectangle_of_15_18 (rectangle_lower K) recovery

/-- With the separated recovery sequence, the coefficient in the
long-rectangle argument can be increased to D/R = 89/262. -/
theorem tension_floor {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) (recovery : RectangleRecovery18 B c)
    {ν : Pt} (hu : unit ν) : 89/262 ≤ c ν := by
  let w := c (perp ν)+c (opp (perp ν))
  have h (p : ℝ) (hp : 0 < p) : (89/131)*p ≤ 2*p*c ν + w := by
    obtain ⟨Y,hy,hy'⟩ := recovery ν hu p hp
    by_contra! hn
    let d := ((89/131)*p-(2*p*c ν+w))/3
    have hd : 0 < d := by unfold d; linarith
    obtain ⟨T,h1,h2⟩ := ((rectangle_limit K hu hp hy hd).and (hy' d hd)).exists
    rw [(tensionSymmetry realField hb hc hu).2] at h2
    change excessPerLength B Y T ≤ p*(c ν+c ν)+w+d at h2
    unfold d at *
    linarith [le_max_left p 1]
  by_contra! hn
  have hd : 0 < 89/131-2*c ν := by linarith
  let p := (|w|+1)/(89/131-2*c ν)
  have hp : 0 < p := by unfold p; positivity
  have he : p*(89/131-2*c ν) = |w|+1 := div_mul_cancel₀ _ hd.ne'
  linarith only [h p hp,he,le_abs_self w]

theorem inner_disk {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) (recovery : RectangleRecovery18 B c)
    {x : Pt} (hx : Real.sqrt (norm2 x) ≤ 89/262) : wulff c x := by
  intro ν hu
  exact (le_abs_self _).trans ((unit_dot hu x).trans (hx.trans (tension_floor hb K hc recovery hu)))

end PlanarLJ.RealCheck
