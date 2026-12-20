import CapLabels
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e C : ℝ} {η : ℕ → ℝ}
  {z : Pt → Pt} {Z : ℕ → Pt → Pt} {K : Set Pt}

structure Converges (Z : ℕ → Pt → Pt) (z : Pt → Pt) : Prop where
  regular : Integrable z
  first : Tendsto (fun j => separation (Prod.fst ∘ Z j) (Prod.fst ∘ z)) atTop (𝓝 0)
  second : Tendsto (fun j => separation (Prod.snd ∘ Z j) (Prod.snd ∘ z)) atTop (𝓝 0)

theorem Converges.subseq (hc : Converges Z z) {u : ℕ → ℕ} (hu : StrictMono u) :
    Converges (Z ∘ u) z :=
  ⟨hc.regular,hc.first.comp hu.tendsto_atTop,hc.second.comp hu.tendsto_atTop⟩

theorem Converges.pointwise (hc : Converges Z z)
    (hs : ∀ j, Sample K (Prod.fst ∘ Z j) ∧ Sample K (Prod.snd ∘ Z j)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ᵐ x, Tendsto (fun j => Z (v j) x) atTop (𝓝 (z x)) := by
  have h₁ := in_measure (fun j => (hs j).1.integrable) hc.regular.fst hc.first
  have h₂ := in_measure (fun j => (hs j).2.integrable) hc.regular.snd hc.second
  obtain ⟨u,hu,hf⟩ := h₁.exists_seq_tendsto_ae
  obtain ⟨v,hv,hg⟩ := (h₂.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  filter_upwards [hf,hg] with x hx hy
  exact (hx.comp hv.tendsto_atTop).prodMk_nhds hy

/-- Properties obtained before any use of the boundary energy. -/
structure Profile (K : Set Pt) (C : ℝ) (z : Pt → Pt) : Prop where
  first : Variation (Prod.fst ∘ z) C
  second : Variation (Prod.snd ∘ z) C
  values : ∀ᵐ x, (z x = origin ∨ unit (z x)) ∧ (x ∉ K → z x = origin)

theorem profile_of_convergence (hc : Converges Z z)
    (hs : ∀ j, Sample K (Prod.fst ∘ Z j) ∧ Sample K (Prod.snd ∘ Z j))
    (hw : ∀ j, Weak (Prod.fst ∘ Z j) C (η j) ∧ Weak (Prod.snd ∘ Z j) C (η j))
    (he : Tendsto η atTop (𝓝 0)) (hr : ∀ j x, Z j x = origin ∨ unit (Z j x)) :
    Profile K C z := by
  refine ⟨variation_limit (fun j => (hs j).1.integrable) hc.regular.fst hc.first
      (fun j => (hw j).1) he,
    variation_limit (fun j => (hs j).2.integrable) hc.regular.snd hc.second
      (fun j => (hw j).2) he,?_⟩
  obtain ⟨v,_,hv⟩ := hc.pointwise hs
  have h₀ : IsClosed {a : Pt | unit a} := by
    unfold unit norm2 dot
    exact isClosed_eq (by fun_prop) continuous_const
  filter_upwards [hv] with x hx
  constructor
  · exact (isClosed_singleton (x := (origin:Pt)) |>.union h₀).mem_of_tendsto hx
      (Eventually.of_forall fun j => hr _ _)
  intro hm
  apply tendsto_nhds_unique hx
  apply tendsto_const_nhds.congr'
  filter_upwards with j
  have hx₁ : (Z (v j) x).1 = 0 := of_not_not fun hn => hm ((hs _).1.inside hn)
  have hx₂ : (Z (v j) x).2 = 0 := of_not_not fun hn => hm ((hs _).2.inside hn)
  exact (Prod.ext hx₁ hx₂).symm

theorem pair_compact
    (hs : ∀ j, Sample K (Prod.fst ∘ Z j) ∧ Sample K (Prod.snd ∘ Z j))
    (hw : ∀ j, Weak (Prod.fst ∘ Z j) C (η j) ∧ Weak (Prod.snd ∘ Z j) C (η j))
    (he : Tendsto η atTop (𝓝 0)) (hr : ∀ j x, Z j x = origin ∨ unit (Z j x)) :
    ∃ u z, StrictMono u ∧ Converges (Z ∘ u) z ∧ Profile K C z := by
  obtain ⟨u,f,hu,hf,hu'⟩ := compact (fun j => (hs j).1) (fun j => (hw j).1) he
  obtain ⟨v,g,hv,hg,hv'⟩ := compact (fun j => (hs (u j)).2) (fun j => (hw (u j)).2)
    (he.comp hu.tendsto_atTop)
  have h := hu.comp hv
  have hc : Converges (Z ∘ (u ∘ v)) (fun x => (f x,g x)) :=
    ⟨hf.prodMk hg,hu'.comp hv.tendsto_atTop,hv'⟩
  exact ⟨_,_,h,hc,profile_of_convergence hc (fun j => hs (u (v j))) (fun j => hw (u (v j)))
    (he.comp h.tendsto_atTop) (fun j => hr _)⟩

/-- The two estimates supplied by the fits on good faces. -/
def Fitted (Z : ℕ → Pt → Pt) (C : ℝ) : Prop :=
  ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop,
    Weak (Prod.fst ∘ Z j) C (η j) ∧ Weak (Prod.snd ∘ Z j) C (η j)

/-- The macroscopic labels converge along one common subsequence.
Neither a particle limit nor any bound on the variation of the
piecewise constant labels is assumed. -/
theorem compact_tags (H : Confined B h Y e) (hw : Fitted (tags h Y) C) :
    ∃ u z, StrictMono u ∧ Converges (tags h Y ∘ u) z ∧ Profile (box B) C z := by
  obtain ⟨η,he,hη⟩ := hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((sample_pair H).and hη)
  let v : ℕ → ℕ := fun j => N+j
  have hv : StrictMono v := fun _ _ h' => Nat.add_lt_add_left h' N
  obtain ⟨u,z,hu,hc,hz⟩ := pair_compact (Z := tags h Y ∘ v)
    (fun j => (hN (v j) (Nat.le_add_right _ _)).1)
    (fun j => (hN (v j) (Nat.le_add_right _ _)).2) (he.comp hv.tendsto_atTop)
    (fun _ _ => tag_range _ _ _ _)
  exact ⟨v ∘ u,z,hv.comp hu,hc,hz⟩

end Smooth

end PlanarLJ.Cap
