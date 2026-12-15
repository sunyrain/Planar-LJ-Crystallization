import RectMeasure
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open MeasureTheory Set Filter Topology

private theorem indicator_int {U : Set Pt} (hc : IsCompact U) :
    Integrable (U.indicator (1 : Pt → ℝ)) volume := by
  apply (integrable_indicator_iff hc.measurableSet).mpr
  exact integrableOn_const hc.measure_lt_top.ne

/-- The strips may overlap. Only their individual areas are needed. -/
theorem area_cover {A : Set Pt} (ha : IsCompact A) {f : Pt → ℝ}
    (hf : Integrable f volume) (hn : ∀ x, 0 ≤ f x)
    (W : Config ℝ) (U : Pt → Set Pt) {d : ℝ}
    (hu : ∀ w, IsCompact (U w)) (hv : ∀ w, volume.real (U w) = d)
    (hcover : ∀ x ∈ A, 1 ≤ f x ∨ ∃ w ∈ W, x ∈ U w) :
    volume.real A ≤ (∫ x, f x) + W.length*d := by
  induction W generalizing f with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul,add_zero,← integral_indicator_one ha.measurableSet]
    apply integral_mono (indicator_int ha) hf
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact (hcover x hx).resolve_right (by simp)
    · rw [indicator_of_notMem hx]
      exact hn x
  | cons w W ih =>
    let g := (U w).indicator (1 : Pt → ℝ)
    have hgi : Integrable g volume := indicator_int (hu w)
    have hgn (x : Pt) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) x
    have hsum := ih (hf.add hgi) (fun x => add_nonneg (hn x) (hgn x)) (by
      intro x hx
      rcases hcover x hx with h | ⟨z,hz,hu'⟩
      · exact Or.inl (le_add_of_le_of_nonneg h (hgn _))
      rcases List.mem_cons.mp hz with rfl|hz'
      · left
        change 1 ≤ f x + (U z).indicator 1 x
        rw [indicator_of_mem hu']
        exact le_add_of_nonneg_left (hn x)
      · exact Or.inr ⟨z,hz',hu'⟩)
    have hge : (∫ x, g x) = d := (integral_indicator_one (hu w).measurableSet).trans (hv w)
    rw [integral_add' hf hgi,hge] at hsum
    rw [List.length_cons,Nat.cast_succ]
    linarith

theorem rectangle_side {ν : Pt} {X : Config ℝ} {t T p : ℝ}
    (hu : unit ν) (hs : Sep (855/1000) X) (hg : Generic (X.map (coord ν)) t)
    (ht : 0 ≤ t) (hT : 0 < T) (hp : 0 < p) (u : Bool) :
    T*(p-∫ x, rectErr ν p T X x) ≤
      (freeList (X.map (coord ν)) t u).length*(131/100*(1+t)) := by
  let d := 131/100*(1+t)
  let U (w : Pt) := stripSet ν t ((sx t w-d)/T) (sx t w/T)
  have hc : IsCompact (rectSet ν p) := by rw [rect_strip]; exact strip_compact hu _ _ _
  have hm (w : Pt) : volume.real (U w) = d/T := by
    have hd : 0 ≤ d := by unfold d; positivity
    unfold U
    rw [strip_area hu _ (div_le_div_of_nonneg_right (sub_le_self _ hd) hT.le)]
    ring
  have hh := area_cover hc (rect_integrable hu p hT X) (fun _ => norm_nonneg _)
    (freeList (X.map (coord ν)) t u) U (fun _ => strip_compact hu _ _ _) hm (by
      intro x hx
      by_cases hz : label Real.sqrt 1 0 X (scale T x) = origin
      · left
        rw [rectErr,hz,Set.indicator_of_mem hx,show asComplex origin = 0 from rfl]
        simp
      · obtain ⟨w,hw,h₁,h₂⟩ := label_cover hu hs hg ht hT u hz
        exact Or.inr ⟨w,hw,mem_strip.mpr ⟨⟨h₁,h₂⟩,hx.1⟩⟩)
  rw [rect_area hu hp] at hh
  have h := mul_le_mul_of_nonneg_left hh hT.le
  unfold d at h
  field_simp at h
  linarith only [h]

/-- For every finite separated configuration and every positive scale.
In particular there is no assumption of proximity to a minimizer. -/
theorem finite_rectangle {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {X : Config ℝ} {T p : ℝ} (hu : unit ν) (hs : Sep (855/1000) X)
    (hT : 0 < T) (hp : 0 < p) :
    (89/131)*(p-∫ x, rectErr ν p T X x) ≤ (energy B X-X.length*eStar B)/T := by
  let E := energy B X-X.length*eStar B
  let D := (89/131)*(p-∫ x, rectErr ν p T X x)*T
  have aux {δ : ℝ} (hδ : 0 < δ) : D ≤ (1+δ)*E := by
    obtain ⟨t,h₁,h₂,hg⟩ := near_generic (X.map (coord ν)) hδ
    have h := vacancy_lower K hg (coord_sep hu hs)
    rw [List.length_map,coord_energy hu] at h
    have he : 0 ≤ E := le_trans (by positivity) h
    have hm := mul_le_mul_of_nonneg_right (add_le_add_right h₂.le 1) he
    apply le_trans _ (show (1+t)*E ≤ (1+δ)*E by linarith only [hm])
    unfold E D
    linarith only [rectangle_side hu hs hg h₁.le hT hp true,
      rectangle_side hu hs hg h₁.le hT hp false,
      mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+t)]
  apply (le_div_iff₀ hT).mpr
  change D ≤ E
  apply ge_of_tendsto (show Tendsto (fun x : ℝ => (1+x)*E) (𝓝[>] 0) (𝓝 E) by
      simpa using (((continuous_const.add continuous_id').mul continuous_const :
        Continuous (fun x : ℝ => (1+x)*E)).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto)
  exact eventually_mem_nhdsWithin.mono (fun _ h => aux h)

end PlanarLJ.RealCheck
