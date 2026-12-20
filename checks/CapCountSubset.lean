import CapCountBase
import CapDegreeCount
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Real Classical

namespace Star

variable {X : Config ℝ} {x y z : Pt} {t : Triple}

theorem aperture (hg : GoodTriple X x y z) : ratio x y z < 2/5 := by
  have hc : cos (2*(π/5)) ≤ 1/3 := by
    rw [cos_two_mul,cos_pi_div_five]
    have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hl : √5 ≤ 7/3 := by nlinarith only [he,sqrt_nonneg 5]
    linarith only [he,hl]
  by_contra! h
  have hi := mul_le_mul_of_nonneg_left (ratio_bounds x y z).2 pi_pos.le
  have hl : 2*(π/5) ≤ π*ratio x y z := by
    linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hu := (strictAntiOn_cos.antitoneOn
    (show 2*(π/5) ∈ Set.Icc (0:ℝ) π by constructor <;> linarith only [pi_pos])
    ⟨by linarith only [pi_pos,hl],by linarith only [hi]⟩ hl).trans hc
  have hp : 0 ≤ 2 * len z x * len x y := mul_nonneg
    (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)
  obtain ⟨_,_,_,_,ha,hb,hd⟩ := hg
  linarith only [(ratio_angle x y z).2,mul_le_mul_of_nonneg_left hu hp,
    sq_nonneg (len z x - len x y),len_sq z x,len_sq x y,len_sq y z,ha.1,hb.2,hd.1]

theorem angle_bound (ht : t ∈ triples X) (hx : x ∈ corners t) : angleAt x t < 2/5 := by
  have hg := (mem_triples.mp ht).1
  have h₁ := leftNeq hg.2.2.2.1
  have h₂ := leftNeq (leftCyc hg.2.2.2.1)
  have h₃ := leftNeq (leftCyc (leftCyc hg.2.2.2.1))
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · simpa [angleAt,h₁,h₃.symm] using aperture hg
  · simpa [angleAt,h₁.symm,h₂] using aperture (goodCyc hg)
  simpa [angleAt,h₂.symm,h₃] using aperture (goodCyc (goodCyc hg))

def faces (X : Config ℝ) (x : Pt) := (triples X).filter fun t => x ∈ corners t

theorem sum_faces (X : Config ℝ) (x : Pt) :
    (∑ t ∈ faces X x, angleAt x t) = ∑ t ∈ triples X, angleAt x t := by
  rw [faces,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  rename_i he
  simp [corners] at he
  simp [angleAt,he.1,he.2.1,he.2.2]

/-- A complete star has at least six distinct incident faces, even if
the input list repeats a site. -/
theorem six (hc : Complete X x) : 6 ≤ (faces X x).card := by
  by_contra! h
  have he := (sum_faces X x).trans hc
  have hn : (faces X x).Nonempty := by
    by_contra! h₀
    simp [Finset.not_nonempty_iff_eq_empty.mp h₀] at he
  have h₁ : (∑ t ∈ faces X x, angleAt x t) < ∑ _t ∈ faces X x, (2/5:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hn
    intro t ht
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
    exact angle_bound ht hx
  rw [he,Finset.sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((faces X x).card:ℝ) ≤ 5 := by exact_mod_cast (show (faces X x).card ≤ 5 by omega)
  linarith only [h₁,h₂]

theorem mono {Z : Config ℝ} (hz : Z ⊆ X) (x : Pt) : faces Z x ⊆ faces X x := by
  intro t ht
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨⟨ha,hb,hc,hg⟩,ho⟩ := mem_triples.mp ht
  exact Finset.mem_filter.mpr ⟨mem_triples.mpr ⟨⟨hz ha,hz hb,hz hc,hg⟩,ho⟩,hx⟩

end Star

/-- A deletion cannot repair a defective site. If its remaining star
were complete, the original six-face cap would force all faces to survive. -/
theorem subset_bad {X Z : Config ℝ} {x : Pt} (_hx : X.Nodup) (hw : Wide X)
    (hz : Z ⊆ X) (hb : x ∈ bad X) (hm : x ∈ Z) : x ∈ bad Z := by
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,fun hc => (Finset.mem_filter.mp hb).2 ?_⟩
  have he := Finset.eq_of_subset_of_card_le (Star.mono hz x)
    ((triple_degree hw x).trans (Star.six hc))
  unfold Complete
  rw [← Star.sum_faces,← he,Star.sum_faces]
  exact hc

end PlanarLJ.Cap.Count
