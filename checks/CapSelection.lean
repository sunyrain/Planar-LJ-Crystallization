import CapShape
import CapBalance
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ}

/-- The recovery input is only the scalar upper bound (21). -/
def Upper (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → PlanarLJ.Extraction.Eventually
    (fun n => excess B Real.sqrt F n < leading B Real.sqrt S + d)

theorem upper_of_polygons (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hp : PolygonTests18 B S.c) :
    Upper B S F := equation21 realField hb hs hm hp

private theorem upper_limit (hr : Upper B S F) {f : ℕ → ℕ} (hf : Increasing f)
    {e : ℝ} (he : limit (fun j => excess B Real.sqrt F (f j)) e) :
    e ≤ leading B Real.sqrt S := by
  by_contra! h
  let d := (e-leading B Real.sqrt S)/2
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨N,hN⟩ := hr d hd
  obtain ⟨L,hL⟩ := he d hd
  have h₁ := hN (f (L+N)) (le_trans (by omega : N ≤ L+N) (grows hf _))
  have h₂ := hL (L+N) (by omega)
  change modR (excess B Real.sqrt F (f (L+N)) - e) < d at h₂
  rw [abs_modR] at h₂
  have hl := (abs_lt.mp h₂).1
  unfold d at hl h₁
  linarith only [hl,h₁]

/-- Analytic interface at or below the threshold. In the application z
is a limiting field of solid area b, P its exterior energy and T its interior
variation. The implication in extract identifies the empirical and label
limits on the very same subsequence when z is a single Wulff crystal. -/
structure Limits (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ) where
  Z : Type
  P : Z → ℝ
  T : Z → ℝ
  single : Z → Prop
  geometry : ∀ z, leading B Real.sqrt S ≤ P z + circumRadius S.c * T z / 12
  equality : ∀ z, T z = 0 → P z = leading B Real.sqrt S → single z
  extract : ∀ X, GroundSequence B F X → ∀ f, Increasing f → ∀ e,
    limit (fun j => excess B Real.sqrt F (f j)) e → 0 ≤ e → e ≤ upperC B →
    e ≤ leading B Real.sqrt S →
    ∃ g z, Increasing g ∧ 0 ≤ T z ∧ P z + T z/6 ≤ e ∧
      (single z → ∃ p u, unit u ∧ jointAlong B Real.sqrt S X (fun j => f (g j)) p u)

/-- Separate exterior and interior estimates suffice for the scalar
lower bound in extract. -/
theorem limit_lower {μ P T : Measure Pt} [IsFiniteMeasure μ] [IsFiniteMeasure P]
    [IsFiniteMeasure T] {e : ℝ} (hc : Charges μ P T) (he : μ.real Set.univ ≤ e) :
    0 ≤ T.real Set.univ ∧ P.real Set.univ + T.real Set.univ / 6 ≤ e :=
  ⟨measureReal_nonneg,(add_charges hc MeasurableSet.univ).trans he⟩

private theorem select_subsequence (hb : B.correct) (K : Comparison B Real.sqrt)
    (hs : S.correct B Real.sqrt) (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    (hr : Upper B S F) (H : Limits B S F)
    {X : ℕ → Config ℝ} (hx : GroundSequence B F X) {f : ℕ → ℕ} (hf : Increasing f) :
    ∃ g p u, Increasing g ∧ unit u ∧
      limit (fun j => excess B Real.sqrt F (f (g j))) (leading B Real.sqrt S) ∧
      jointAlong B Real.sqrt S X (fun j => f (g j)) p u := by
  obtain ⟨g,e,hg,he,h0,h1⟩ := energyExtraction realField hb hm hbulk hf
  have hfg := increaseComp hf hg
  have hup := upper_limit hr hfg he
  obtain ⟨k,z,hk,ht,hlo,hrig⟩ := H.extract X hx _ hfg e he h0 h1 hup
  have hM : circumRadius S.c < 2 := by linarith only [(radius_direct hb K hs.1).2]
  obtain ⟨ht0,hp,heq⟩ := zero_gap ht hM hlo (H.geometry z) hup
  obtain ⟨p,u,hu,hj⟩ := hrig (H.equality z ht0 hp)
  refine ⟨fun j => g (k j),p,u,increaseComp hg hk,hu,?_,hj⟩
  rw [← heq]
  exact along he hk

/-- Conditional selection, without a vacuum or exposed-site premise. -/
theorem conclusions (hb : B.correct) (K : Comparison B Real.sqrt)
    (hs : S.correct B Real.sqrt) (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    (hr : Upper B S F) (H : Limits B S F) : RealConclusions B S F := by
  apply interpret hs
  · let X := fun n => Classical.choose (hm n).1
    have hx : GroundSequence B F X := fun n => Classical.choose_spec (hm n).1
    intro d hd
    apply subseqCriterion
    intro f hf
    obtain ⟨g,_,_,hg,_,he,_⟩ := select_subsequence hb K hs hm hbulk hr H hx hf
    exact ⟨g,hg,he d hd⟩
  · intro X hx
    have hj : joint B Real.sqrt S X := by
      intro f hf
      obtain ⟨g,p,u,hg,hu,_,hj⟩ := select_subsequence hb K hs hm hbulk hr H hx hf
      exact ⟨g,p,u,hg,hu,hj⟩
    have hsync := synchronize hb K hm hs hx hj
    exact ⟨synchronizedShape hsync,hsync⟩

/-- Exactly the original real-number target. The kernel, recovery
and field-limit inputs are left explicit. -/
theorem selection
    (kernel : ∀ B : Bulk ℝ, B.correct → Nonempty (Comparison B Real.sqrt))
    (upper : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt → Upper B S F)
    (fields : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      Nonempty (Limits B S F)) : RealTarget := by
  obtain ⟨B,hb⟩ := bulkExists realField
  obtain ⟨F,hm⟩ := minimumSequence realField hb
  obtain ⟨K⟩ := kernel B hb
  have hbulk := finiteSharp realField hb packing_eleven K
  obtain ⟨c,hc⟩ := cellLawExists realField hb hbulk
  obtain ⟨A,hs⟩ := surfaceCorrect realField hc (interior_direct hb K hc)
  obtain ⟨H⟩ := fields B hb hbulk F hm _ hs
  exact ⟨B,⟨c,A⟩,F,hb,hs,hm,conclusions hb K hs hm hbulk (upper B hb hbulk F hm _ hs) H⟩

end PlanarLJ.Cap
