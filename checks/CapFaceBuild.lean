import CapArea
import CapDegreeCount
import CapStrain
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Classical
variable {B : Bulk ℝ} {X : Config ℝ}

/-- Count the incidences in both orders, allowing repeated entries in X. -/
theorem triples_card (hw : Wide X) : (triples X).card ≤ 2 * X.length := by
  have he (t : Triple) (ht : t ∈ triples X) :
      (∑ x ∈ X.toFinset, if x ∈ corners t then (1:ℕ) else 0) = 3 := by
    rw [← Finset.card_filter,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (triple_corners ht).2,(triple_corners ht).1]
  have h : (triples X).card * 3 ≤ X.toFinset.card * 6 := by
    rw [← Finset.sum_const_nat he,Finset.sum_comm]
    apply Finset.sum_le_card_nsmul
    intro x _
    rw [← Finset.card_filter]
    exact triple_degree hw x
  have hx := X.toFinset_card_le
  omega

private def tripleAt (X : Config ℝ) (i : Fin (triples X).card) : Triple :=
  ((triples X).equivFin.symm i).val

private theorem tripleAt_mem (i : Fin (triples X).card) :
    tripleAt X i ∈ triples X :=
  ((triples X).equivFin.symm i).property

private def region (N : ℕ) (p : Pt) (t : Triple) :=
  openFace N p t.1 t.2.1 t.2.2

/-- The original label has a witness at every nonzero point, including
without a positivity assumption on the scaling index. -/
private theorem region_cover (N : ℕ) (p y : Pt) (hy : label Real.sqrt N p X y ≠ origin) :
    ∃ i, y ∈ region N p (tripleAt X i) := by
  have hw : ∃ u, labelWitness Real.sqrt N p X y u := by
    by_contra hn
    exact hy (by rw [label,dif_neg hn])
  obtain ⟨_,a,ha,b,hb,c,hc,hab,hac,ht,h₁,h₂,h₃,ha',hb',hc',_⟩ := hw
  have he : (a,b,c) ∈ triples X :=
    mem_triples.mpr ⟨⟨ha,hb,hc,ht,h₁,h₂,h₃⟩,hab,hac⟩
  refine ⟨(triples X).equivFin ⟨_,he⟩,?_⟩
  rw [tripleAt,Equiv.symm_apply_apply]
  exact ⟨ha',hb',hc'⟩

/-- Use all positively ordered good faces, in the translation of the
label. No triangulation and no choices on triangle boundaries are needed. -/
def goodFaces (hw : Wide X) (N : ℕ) (p : Pt) : Faces X N p where
  n := (triples X).card
  A i := region N p (tripleAt X i)
  c i := corners (tripleAt X i)
  mesh := 2 / √(N : ℝ)
  measurable _ := openFace_measurable _ _ _ _ _
  finite _ := openFace_finite _ _ _ _ _
  vertices i := triple_corners (tripleAt_mem i)
  degree x _ := by
    apply le_trans _ (triple_degree hw x)
    apply Finset.card_le_card_of_injOn (tripleAt X)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨tripleAt_mem i,(Finset.mem_filter.mp hi).2⟩
    intro i _ j _ he
    exact (triples X).equivFin.symm.injective (Subtype.ext he)
  near i _ hx _ hy := by
    simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx
    exact openFace_near (mem_triples.mp (tripleAt_mem i)).1 hx hy
  cover := by
    filter_upwards with y
    exact region_cover N p y

private def excessArea (B : Bulk ℝ) (N : ℕ) (p : Pt) (t : Triple) :=
  max 0 (volume.real (region N p t) - B.b/N/2)

private theorem sum_excessArea (hw : Wide X) (N : ℕ) (p : Pt) :
    (goodFaces hw N p).loss B = ∑ t ∈ triples X, excessArea B N p t := by
  exact ((triples X).equivFin.symm.sum_comp (fun t => excessArea B N p t.val)).trans
    (Finset.sum_attach _ _)

private theorem excessArea_sq (hb : B.correct) {t : Triple} (ht : t ∈ triples X)
    (N : ℕ) (p : Pt) : (excessArea B N p t)^2 ≤ 27/8 * strain t / (N:ℝ)^2 := by
  have hg := (mem_triples.mp ht).1
  let r := turn t.1 t.2.1 t.2.2
  have hu : (r - B.b)^2 ≤ 27/2 * strain t := turn_excess_small hb hg
  rw [excessArea,region,openFace_area_eq hg N p,
    show r/(2*(N:ℝ)) - B.b/N/2 = (r-B.b)/(2*N) by ring]
  have hm := max_le (abs_nonneg ((r-B.b)/(2*N))) (le_abs_self _)
  apply (pow_le_pow_left₀ (le_max_left _ _) hm 2).trans
  rw [sq_abs,div_pow]
  exact (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq (by ring)

/-- Cauchy--Schwarz, with at most 2N faces and the squared area
estimate per face. At N = 0 both sides vanish by the same normalization. -/
theorem loss_square_small (hb : B.correct) (hw : Wide X) (N : ℕ) (p : Pt)
    (hn : X.length = N) :
    ((goodFaces hw N p).loss B)^2 ≤ 27/4 * (∑ t ∈ triples X, strain t) / (N:ℝ) := by
  rw [sum_excessArea]
  have hc : ((triples X).card:ℝ) ≤ 2 * (N:ℝ) := by
    exact_mod_cast hn ▸ triples_card hw
  have he := Finset.sum_mul_sq_le_sq_mul_sq (triples X)
    (fun _ => (1:ℝ)) (excessArea B N p)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at he
  apply he.trans
  have hu := Finset.sum_le_sum (s := triples X) (fun t ht => excessArea_sq hb ht N p)
  apply (mul_le_mul hc hu (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  rw [← Finset.sum_div,← Finset.mul_sum]
  by_cases h : (N:ℝ) = 0
  · simp [h]
  field_simp
  ring

theorem loss_square (hb : B.correct) (hw : Wide X) (N : ℕ) (p : Pt) (hn : X.length = N) :
    ((goodFaces hw N p).loss B)^2 ≤ 1000 * (∑ t ∈ triples X, strain t) / (N:ℝ) := by
  apply (loss_square_small hb hw N p hn).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun t _ => strain_nonneg t))
    (by positivity)

end PlanarLJ.Cap
