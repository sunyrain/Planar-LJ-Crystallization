import CapCountSubset
import CapLedger
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical
open Push

variable {B : Bulk ℝ} {X Z : Config ℝ} {x : Pt} {t : Triple}

namespace Star

theorem reach (ht : t ∈ triples X) (hx : x ∈ corners t) :
    ∀ y ∈ corners t, len x y ≤ 1.02 := by
  have hl {a b : Pt} (h : bond a b) : len a b ≤ 1.02 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.2]⟩
  have h₀ (a : Pt) : len a a ≤ 1.02 := by norm_num [len,d2,norm2,dot,csub]
  obtain ⟨⟨_,_,_,_,ha,hb,hc⟩,_⟩ := mem_triples.mp ht
  intro y hy
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
  · exact h₀ _
  · exact hl ha
  · rw [len_symm]; exact hl hc
  · rw [len_symm]; exact hl ha
  · exact h₀ _
  · exact hl hb
  · exact hl hc
  · rw [len_symm]; exact hl hb
  exact h₀ _

/-- The entire star is determined in the closed short-bond neighbourhood,
regardless of overlap among the candidate triples. -/
theorem local_faces (h : ∀ y ∈ X, len x y ≤ 1.02 → y ∈ Z) :
    faces X x ⊆ faces Z x := by
  intro t ht
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨⟨ha,hb,hc,hg⟩,ho⟩ := mem_triples.mp ht
  have hh := reach ht hx
  exact Finset.mem_filter.mpr ⟨mem_triples.mpr
    ⟨⟨h _ ha (hh _ (by simp [corners])),h _ hb (hh _ (by simp [corners])),
      h _ hc (hh _ (by simp [corners])),hg⟩,ho⟩,hx⟩

theorem local_bad (h : ∀ y ∈ X, len x y ≤ 1.02 → y ∈ Z)
    (k : ∀ y ∈ Z, len x y ≤ 1.02 → y ∈ X) (hx : x ∈ bad X) : x ∈ bad Z := by
  obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
  have he := Finset.Subset.antisymm (local_faces h) (local_faces k)
  refine Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (h x (List.mem_toFinset.mp hx) ?_),fun hc => hn ?_⟩
  · norm_num [len,d2,norm2,dot,csub]
  unfold Complete
  rw [← sum_faces,he,sum_faces]
  exact hc

def nearby (X : Config ℝ) (y : Pt) :=
  X.toFinset.filter fun x => len x y ≤ 1.02

def affected (X Z : Config ℝ) :=
  (X.toFinset \ Z.toFinset).biUnion (nearby X)

theorem unchanged (hx : x ∈ X) (ha : x ∉ affected X Z) :
    ∀ y ∈ X, len x y ≤ 1.02 → y ∈ Z := by
  intro y hy hd
  by_contra hn
  exact ha (Finset.mem_biUnion.mpr ⟨y,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hy,
    fun hh => hn (List.mem_toFinset.mp hh)⟩,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hd⟩⟩)

theorem affected_subset : bad X \ bad Z ⊆ affected X Z ∪ affected Z X := by
  intro x hx
  obtain ⟨hx,hz⟩ := Finset.mem_sdiff.mp hx
  by_contra ha
  rw [Finset.mem_union,not_or] at ha
  have hh := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have h := unchanged hh ha.1
  have hm := h x hh (by norm_num [len,d2,norm2,dot,csub])
  exact hz (local_bad h (unchanged hm ha.2) hx)

theorem affected_card {s : ℝ} {m : ℕ} (hs : PlanarLJ.Analysis.Sep s X) (hp : 0 < s)
    (hm : 0 < m) (hw : 3*1.02 ≤ (m:ℝ)*s) :
    (affected X Z).card ≤ (X.toFinset \ Z.toFinset).card * (m*m) := by
  apply Finset.card_biUnion_le.trans
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro y _
  have h {x : Pt} (hx : x ∈ (nearby X y).toList) : x ∈ X ∧ len x y ≤ 1.02 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hx)
    exact ⟨List.mem_toFinset.mp h₁,h₂⟩
  have ht : PlanarLJ.Analysis.Sep s (nearby X y).toList :=
    ⟨Finset.nodup_toList _,fun a ha b hb => hs.2 a (h ha).1 b (h hb).1⟩
  rw [← Finset.length_toList]
  apply countBox (u := 3*(y.1-1.02)) (v := 3*(y.2-1.02)) hp ht m hm
  intro x hx
  have hd : d2 x y ≤ 1.02^2 := (Real.sqrt_le_iff.mp (h hx).2).2
  simp only [d2,norm2,dot,csub] at hd
  have h₁ := coordBound (by norm_num : (0:ℝ) ≤ 1.02) (a := x.1-y.1)
    (by linarith only [hd,sq_nonneg (x.2-y.2)])
  have h₂ := coordBound (by norm_num : (0:ℝ) ≤ 1.02) (a := x.2-y.2)
    (by linarith only [hd,sq_nonneg (x.1-y.1)])
  unfold column
  rw [natR_real]
  constructor <;> constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hw]

end Star
end PlanarLJ.Cap.Count
