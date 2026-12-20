import CapBV
import CapLabelSum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {K : Set Pt} {N : ℕ} {p : Pt} {X : Config ℝ}
  {B : Bulk ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}

def tags (h : ℕ → ℕ) (Y : ℕ → Layer) (j : ℕ) :=
  label Real.sqrt (h j) (Y j).p (Y j).X

def box (B : Bulk ℝ) := Metric.closedBall (0:Pt) (capC B + editsLimit B + 2)

theorem tag_range (N : ℕ) (p : Pt) (X : Config ℝ) (x : Pt) :
    label Real.sqrt N p X x = origin ∨ unit (label Real.sqrt N p X x) := by
  unfold label
  split
  · rename_i hh
    obtain ⟨a,_,b,_,_,_,_,_,ht,_,_,_,_,_,_,he⟩ := Classical.choose_spec hh
    rw [he]
    exact Or.inr (unitSixth (squarePos b a (leftNeq ht).symm))
  exact Or.inl rfl

theorem tag_integrable (N : ℕ) (p : Pt) (X : Config ℝ) (φ : Pt → ℝ)
    (hφ : φ origin = 0) (hv : ∀ u : Pt, |φ u| ≤ ‖asComplex u‖) :
    Integrable (φ ∘ label Real.sqrt N p X) := by
  obtain ⟨R,hR⟩ := label_support N p X
  apply regular_integrable
  refine ⟨⟨R,fun x hx => hR x (fun h₀ => hx (by rw [Function.comp_apply,h₀,hφ]))⟩,
    ⟨1,zero_le_one,fun x => (hv _).trans (label_bound _ _ _ _)⟩,?_⟩
  filter_upwards [label_stable N p X] with x hx
  apply (continuousAt_const (y := φ (label Real.sqrt N p X x))).congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  exact congrArg φ hy

theorem tag_samples (H : Confined B h Y e) (φ : Pt → ℝ) (hφ : φ origin = 0)
    (hv : ∀ u : Pt, |φ u| ≤ ‖asComplex u‖) :
    ∀ᶠ j in atTop, Sample (box B) (φ ∘ tags h Y j) := by
  filter_upwards [H.control,H.mesh.eventually (gt_mem_nhds zero_lt_one)] with j hj he
  refine ⟨isCompact_closedBall _ _,?_,tag_integrable _ _ _ _ hφ hv,
    fun x => (hv _).trans (label_bound _ _ _ _),?_⟩
  · intro x hx
    by_cases h₀ : ∃ u, labelWitness Real.sqrt (h j) (Y j).p (Y j).X x u
    · obtain ⟨_,a,ha,b,hb,c,hc,_,_,ht,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h₀
      have hg : GoodTriple (Y j).X a b c := ⟨ha,hb,hc,ht,h₁,h₂,h₃⟩
      have ho : x ∈ openFace (h j) (Y j).p a b c := ⟨h₄,h₅,h₆⟩
      have hr := openFace_near hg (Or.inl rfl) ho
      have hr' : (Y j).point a = relocate Real.sqrt (h j) (Y j).p a := by
        rw [Layer.point,relocate,hj.1,natR_real]
      rw [← hr'] at hr
      have hε : 2 / √(h j:ℝ) = 2*(Y j).ε := by rw [hj.1]; ring
      rw [box,Metric.mem_closedBall]
      refine (dist_triangle x ((Y j).point a) 0).trans ?_
      have hu : dist ((Y j).point a) 0 ≤ capC B + editsLimit B := hj.2.2.2.2 _ ha
      linarith only [hu,he,hr,hε]
    exact False.elim (hx (by rw [Function.comp_apply,tags,label,dif_neg h₀,hφ]))
  filter_upwards [label_stable (h j) (Y j).p (Y j).X] with x hx
  exact hx.mono fun _ hy => congrArg φ hy

theorem sample_pair (H : Confined B h Y e) :
    ∀ᶠ j in atTop, Sample (box B) (Prod.fst ∘ tags h Y j) ∧
      Sample (box B) (Prod.snd ∘ tags h Y j) :=
  (tag_samples H Prod.fst rfl (fun u => Complex.abs_re_le_norm (asComplex u))).and
    (tag_samples H Prod.snd rfl (fun u => Complex.abs_im_le_norm (asComplex u)))

end Smooth

end PlanarLJ.Cap
