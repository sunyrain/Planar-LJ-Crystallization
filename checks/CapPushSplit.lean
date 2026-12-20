import CapPushTriangle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

/-- Connectivity at radius 2.10. A side exactly at the cutoff can
be omitted because both the flux and the adjustment are then zero. -/
def splitFace (a b c : Pt) : List Piece :=
  if len a b < 21/10 then
    if len b c < 21/10 ∨ len c a < 21/10 then [whole a b c]
    else [joined a b c,alone c a b]
  else if len b c < 21/10 then
    if len c a < 21/10 then [whole a b c]
    else [joined b c a,alone a b c]
  else if len c a < 21/10 then [joined c a b,alone b c a]
  else [alone a b c,alone b c a,alone c a b]

/-- Directed edge weights do not cross the diameter cutoff. -/
def Truncated {M : Type} [Zero M] (f : Pt → Pt → M) : Prop :=
  ∀ a b, 21/10 ≤ len a b → f a b = 0

structure Splits (X : Config ℝ) (a b c : Pt) (L : List Piece) : Prop where
  shape : ∀ g ∈ L, g.Shape
  mesh : ∀ g ∈ L, g.OnMesh X
  tally : ∀ d k, Truncated k →
    (L.map (Piece.tally d k)).sum = (whole a b c).tally d k
  current : ∀ f, Truncated f →
    (L.map (Piece.current f)).sum = f a b + f b c + f c a

variable {X : Config ℝ} {a b c : Pt} {L : List Piece}

theorem truncated_of_cut {k : Pt → Pt → ℝ}
    (h : ∀ a b, (131/100:ℝ)^2 ≤ d2 a b → k a b = 0) : Truncated k := by
  intro a b hl
  apply h
  nlinarith only [hl,len_sq a b]

private theorem Splits.back (h : Splits X b c a L) : Splits X a b c L where
  shape := h.shape
  mesh := h.mesh
  tally d k hk := by rw [h.tally d k hk]; simp only [whole,Piece.tally]; ring
  current f hf := by rw [h.current f hf]; ring

private theorem all_linked (h : Delaunay X a b c)
    (hab : len a b ≤ 42/10) (hca : len c a ≤ 42/10) :
    Splits X a b c [whole a b c] where
  shape g hg := by obtain rfl := List.mem_singleton.mp hg; exact shape_whole h.ccw hab hca
  mesh g hg := by obtain rfl := List.mem_singleton.mp hg; exact h
  tally _ _ _ := by simp
  current _ _ := by simp [whole,Piece.current]

private theorem one_link (h : Delaunay X a b c)
    (hab : len a b ≤ 21/10) (hbc : 21/10 ≤ len b c) (hca : 21/10 ≤ len c a) :
    Splits X a b c [joined a b c,alone c a b] where
  shape g hg := by
    simp at hg
    rcases hg with rfl|rfl
    · exact shape_joined h.ccw hab hbc hca
    · exact shape_alone c a b
  mesh g hg := by
    simp at hg
    rcases hg with rfl|rfl
    · exact ⟨h.first,h.second⟩
    · exact h.third
  tally d k hk := by
    have hc := hk c b (by rw [len_symm]; exact hbc)
    have ha := hk a c (by rw [len_symm]; exact hca)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,whole,joined,alone,
      Piece.tally,hk _ _ hbc,hk _ _ hca,hc,ha]
    ring
  current f hf := by simp [joined,alone,Piece.current,hf _ _ hbc,hf _ _ hca]

private theorem no_links (h : Delaunay X a b c)
    (hab : 21/10 ≤ len a b) (hbc : 21/10 ≤ len b c) (hca : 21/10 ≤ len c a) :
    Splits X a b c [alone a b c,alone b c a,alone c a b] where
  shape g hg := by
    simp at hg
    rcases hg with rfl|rfl|rfl <;> exact shape_alone _ _ _
  mesh g hg := by
    simp at hg
    rcases hg with rfl|rfl|rfl
    · exact h.first
    · exact h.second
    · exact h.third
  tally d k hk := by
    have hb := hk b a (by rw [len_symm]; exact hab)
    have hc := hk c b (by rw [len_symm]; exact hbc)
    have ha := hk a c (by rw [len_symm]; exact hca)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,whole,alone,
      Piece.tally,hk _ _ hab,hk _ _ hbc,hk _ _ hca,hb,hc,ha]
    ring
  current f hf := by simp [alone,Piece.current,hf _ _ hab,hf _ _ hbc,hf _ _ hca]

theorem split_sound (h : Delaunay X a b c) : Splits X a b c (splitFace a b c) := by
  unfold splitFace
  split
  · rename_i hab
    split
    · rename_i hbc
      apply all_linked h (by linarith)
      rcases hbc with hbc|hca
      · linarith only [len_triangle c b a,len_symm c b,len_symm b a,hab,hbc]
      linarith
    rename_i hbc
    push Not at hbc
    exact one_link h hab.le hbc.1 hbc.2
  rename_i hab
  split
  · rename_i hbc
    split
    · rename_i hca
      exact all_linked h (by linarith only [len_triangle a c b,len_symm a c,len_symm c b,hca,hbc])
        (by linarith)
    rename_i hca
    exact (one_link h.rot hbc.le (not_lt.mp hca) (not_lt.mp hab)).back
  rename_i hbc
  split
  · rename_i hca
    exact (one_link h.rot.rot hca.le (not_lt.mp hab) (not_lt.mp hbc)).back.back
  rename_i hca
  exact no_links h (not_lt.mp hab) (not_lt.mp hbc) (not_lt.mp hca)

end PlanarLJ.Cap.Push
