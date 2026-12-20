import SelectionThree
import Spectrum
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

/-- An anchored lower curvature bound on the segment actually traversed.
The sign of m is unrestricted (the far-field remainder uses m < 0). -/
structure Bend (f d : ℝ → ℝ) (n s m : ℝ) : Prop where
  value : f n = 0
  slope : d n = 0
  first : ∀ t ∈ Set.uIcc n s, HasDerivAt f (d t) t
  second : ∀ t ∈ Set.uIcc n s, ∃ r, HasDerivAt d r t ∧ 2*m ≤ r

private theorem rise {a b : ℝ} {g : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc a b, ∃ r, HasDerivAt g r t ∧ 0 ≤ r) :
    MonotoneOn g (Set.Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x hx
    obtain ⟨_,hd,_⟩ := h x hx
    exact hd.continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd,_⟩ := h x (interior_subset hx)
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨_,hd,hh⟩ := h x (interior_subset hx)
    rwa [hd.deriv]

/-- One estimate for a contact, a node of the tail, or the anchored
difference between an exact function and a finite approximation. -/
theorem bend_lower {f d : ℝ → ℝ} {n s m : ℝ} (h : Bend f d n s m) :
    m * (s-n)^2 ≤ f s := by
  let g := fun t => f t - m * (t-n)^2
  let v := fun t => d t - 2*m*(t-n)
  have hg (t) (ht : t ∈ Set.uIcc n s) : HasDerivAt g (v t) t := by
    convert (h.first t ht).sub ((((hasDerivAt_id' t).sub_const n).pow 2).const_mul m) using 1
    unfold v
    ring
  have hv : MonotoneOn v (Set.uIcc n s) := by
    apply rise
    intro t ht
    obtain ⟨r,hr,hr'⟩ := h.second t ht
    exact ⟨_,hr.sub (((hasDerivAt_id' t).sub_const n).const_mul (2*m)),by linarith⟩
  have hz : v n = 0 := by simp [v,h.slope]
  have ho : g n ≤ g s := by
    rcases le_total n s with hns | hsn
    · have hm : MonotoneOn g (Set.Icc n s) := by
        apply rise
        intro t ht
        have ht' : t ∈ Set.uIcc n s := Set.Icc_subset_uIcc ht
        exact ⟨_,hg t ht',hz.ge.trans (hv Set.left_mem_uIcc ht' ht.1)⟩
      exact hm (Set.left_mem_Icc.mpr hns) (Set.right_mem_Icc.mpr hns) hns
    · have hm : MonotoneOn (fun x => -g x) (Set.Icc s n) := by
        apply rise
        intro t ht
        have ht' : t ∈ Set.uIcc n s := by rwa [Set.uIcc_of_ge hsn]
        exact ⟨_,(hg t ht').neg,neg_nonneg.mpr ((hv ht' Set.left_mem_uIcc ht.2).trans hz.le)⟩
      exact neg_le_neg_iff.mp (hm (Set.left_mem_Icc.mpr hsn) (Set.right_mem_Icc.mpr hsn) hsn)
  simpa [g,h.value,sub_nonneg] using ho

end PlanarLJ.Cap
