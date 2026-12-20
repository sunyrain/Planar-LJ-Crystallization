import CapWindowLattice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {B : Bulk ℝ} {X : Config ℝ} {Y : Layer} {e a b q u : Pt} {m : ℕ}

private theorem forward (hb : B.correct) (he : unit e)
    (hr : Regular X (tolerance m) (radius m) u) (ha : a ∈ X) (hu : len a u ≤ 3)
    (hs : Ready X B e a (4*tolerance m))
    (hq : len q (axes e u) ≤ 8*pitch m + 1) (hl : Lattice B.b (csub q (axes e a))) :
    ∃ y ∈ X, len (axes e y) q ≤ precision m := by
  obtain ⟨i,j,hi,he'⟩ := grid_target hb hl
  let n := i.natAbs+j.natAbs
  have ht : len q (axes e a) ≤ 8*pitch m + 4 := by
    apply (len_triangle q (axes e u) _).trans
    rw [axes_len he,len_symm u a]
    linarith only [hq,hu]
  have hL : 3 + 2*(n:ℝ) ≤ radius m := by
    unfold radius n; linarith only [ht,hi]
  have hd := tolerance_pos m
  obtain ⟨y,hy,_,_,hh⟩ := walk hb he hd.le hr ha hu hs i j n rfl hL
  rw [he' y] at hh
  refine ⟨y,hy,hh.trans ?_⟩
  have hp := radius_pos m
  have hn : (n:ℝ) ≤ radius m := by linarith only [hL,hp]
  have hx := mul_le_mul hn (by linarith : 4+15*(n:ℝ) ≤ 4+15*radius m) (by positivity) hp.le
  apply (mul_le_mul_of_nonneg_right hx hd.le).trans_eq
  rw [tolerance,mul_div_cancel₀ _ (by positivity)]

theorem len_le {a b : Pt} {r : ℝ} (hr : 0 ≤ r) (h : d2 a b ≤ r^2) : len a b ≤ r := by
  apply le_of_sq_le_sq _ hr
  rwa [len_sq]

private theorem close_same (hs : Loose X) (ha : a ∈ X) (hb : b ∈ X)
    (h : len a b ≤ 8/10) : a = b := by
  by_contra hn
  have hp : 0 ≤ len a b := Real.sqrt_nonneg _
  nlinarith only [h,hp,hs a ha b hb hn,len_sq a b]

private theorem reverse (hb : B.correct) (he : unit e) (hs : Loose X)
    (hr : Regular X (tolerance m) (radius m) u) (ha : a ∈ X) (hu : len a u ≤ 3)
    (ht : Ready X B e a (4*tolerance m)) {y : Pt} (hy : y ∈ X)
    (hd : len y u ≤ 8*pitch m) :
    ∃ q, Lattice B.b (csub q (axes e a)) ∧ len (axes e y) q ≤ precision m := by
  obtain ⟨q,hq,hq'⟩ := round_grid hb (axes e y) (axes e a)
  have hl : len q (axes e u) ≤ 8*pitch m + 1 := by
    apply (len_triangle q (axes e y) _).trans
    rw [axes_len he,len_symm q (axes e y)]
    linarith only [hq',hd]
  obtain ⟨b,hb',h'⟩ := forward hb he hr ha hu ht hl hq
  have hv : y = b := by
    apply close_same hs hy hb'
    rw [← axes_len he]
    apply (len_triangle _ q _).trans
    rw [len_symm q (axes e b)]
    linarith only [hq',h',precision_bound m]
  exact ⟨q,hq,hv.symm ▸ h'⟩

/-- Two-sided matching with one common translate. All ideal sites
are reached from the initial edge. Rounding plus separation gives
the converse and eliminates any need for path independence. -/
theorem matched (hb : B.correct) (he : unit e) (hs : Loose Y.X)
    (hr : Regular Y.X (tolerance m) (radius m) u) (ha : a ∈ Y.X) (hu : len a u ≤ 3)
    (hb' : b ∈ Y.X) (hab : bond a b)
    (hz : dist (sixth (csub b a)) (sixth e) < tolerance m ^ 6 / 2) :
    Matched B Y m e u := by
  have hp : 0 ≤ 8*pitch m := mul_nonneg (by norm_num) (pitch_pos _).le
  have hs' := hr.at_site ha (hu.trans (by linarith only [radius_bound m,hp]))
  have ht := start_ready hb he hs' (tolerance_pos m) hab hb' hz
  have hsquare {x y : Pt} (h : len x y ≤ precision m) : d2 x y ≤ accuracy m := by
    rw [← len_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine ⟨axes e a,?_,?_⟩
  · intro q hq hl
    have hq' := len_le hp hq
    obtain ⟨y,hy,hd⟩ := forward hb he hr ha hu ht (by linarith only [hq'] :
      len q (axes e u) ≤ 8*pitch m + 1) hl
    exact ⟨y,hy,hsquare hd⟩
  intro y hy hq
  obtain ⟨q,hq',hd⟩ := reverse hb he hs hr ha hu ht hy (len_le hp hq)
  exact ⟨q,hq',hsquare hd⟩

end PlanarLJ.Cap.Window
