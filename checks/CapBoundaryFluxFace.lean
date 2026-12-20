import CapBoundaryFluxEdge
import CapStokesForms
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push Metric
open scoped ContDiff
open Classical

open Stokes

variable {f : Pt → ℝ} {v a b c : Pt} {δ r : ℝ} {Z : Layer} {N : ℕ}

/-- Testing a counterclockwise edge current with a quarter-turn of
the desired normal test gives the outward, positive flux. -/
def tangent (v : Pt) (f : Pt → ℝ) (p : Pt) : ℂ := ⟨-v.2*f p,v.1*f p⟩

theorem tangent_norm (hv : unit v) (hn : ∀ x, 0 ≤ f x) (p : Pt) :
    ‖tangent v f p‖ = f p := by
  have he : ‖tangent v f p‖^2 = (f p)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,tangent]
    simp only [unit,norm2,dot] at hv ⊢
    linear_combination (f p)^2 * hv
  exact (sq_eq_sq₀ (norm_nonneg _) (hn _)).mp he

private def proj (v a b : Pt) := v.1*(b.2-a.2) + v.2*(a.1-b.1)

private theorem proj_bound (hv : unit v) (hab : bond a b) : |proj v a b| ≤ 2 := by
  have he : proj v a b ^ 2 + (v.1*(b.1-a.1)+v.2*(b.2-a.2))^2 = len a b ^2 := by
    rw [len_sq]
    simp only [proj,d2,csub,norm2,dot,unit] at hv ⊢
    linear_combination ((b.1-a.1)^2+(b.2-a.2)^2)*hv
  nlinarith only [he,sq_nonneg (v.1*(b.1-a.1)+v.2*(b.2-a.2)),sq_abs (proj v a b),
    bond_upper hab,show 0 ≤ len a b from Real.sqrt_nonneg _]

private def residue (Z : Layer) (v : Pt) (f : Pt → ℝ) (a b : Pt) :=
  proj v a b * (edgeAvg f (Z.point a) (Z.point b) - (f (Z.point a) + f (Z.point b))/2)

private theorem residue_le (hv : unit v) (hab : bond a b) (hd : 0 < δ)
    (hr : 2*Z.ε < r) (ht : ∀ x y : Pt, dist x y < r →
      |edgeAvg f x y - (f x + f y)/2| ≤ δ*dist x y) :
    |residue Z v f a b| ≤ 4*δ*Z.ε := by
  have h := Z.pos
  have hh : dist (Z.point a) (Z.point b) ≤ 2*Z.ε :=
    (step_dist Z a b).trans (by nlinarith only [h,bond_upper hab])
  rw [residue,abs_mul]
  exact (mul_le_mul (proj_bound hv hab) (ht _ _ (hh.trans_lt hr)) (abs_nonneg _) (by norm_num)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hd.le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

def faceTest (Z : Layer) (N : ℕ) (v : Pt) (f : Pt → ℝ) (t : Triple) :=
  v.1 * (∫ x in openFace N Z.p t.1 t.2.1 t.2.2, diff e₁ f x) +
  v.2 * (∫ x in openFace N Z.p t.1 t.2.1 t.2.2, diff e₂ f x)

private theorem face_eq (hf : Test f) (hz : Z.ε = 1/√(N:ℝ))
    (hg : GoodTriple Z.X a b c) (v : Pt) :
    faceTest Z N v f (a,b,c) - Z.ε * endFlux Z (tangent v f) (a,b,c) =
      Z.ε * (residue Z v f a b + residue Z v f b c + residue Z v f c a) := by
  have hp (x) : relocate Real.sqrt N Z.p x = Z.point x := by
    rw [Layer.point,relocate,natR_real,hz]
  have hs : 0 < (N:ℝ) := by
    by_contra! hn
    have h := Z.pos
    simp [hz,le_antisymm hn (Nat.cast_nonneg _)] at h
  have hu : 0 < turn (Z.point a) (Z.point b) (Z.point c) := by
    rw [← hp,← hp,← hp,turn_relocate]
    exact div_pos hg.2.2.2.1 hs
  obtain ⟨h₁,h₂⟩ := triangle hu hf
  simp only [faceTest,openFace,hp,h₁,h₂,residue,proj,endFlux,tangent,
    testPair,Push.asComplex,Complex.sub_re,Complex.sub_im]
  simp only [Layer.point,csub,scale]
  ring

theorem face_bound (hf : Test f) (hz : Z.ε = 1/√(N:ℝ))
    (hv : unit v) (hd : 0 < δ) (hr : 2*Z.ε < r) (ht : ∀ x y : Pt, dist x y < r →
      |edgeAvg f x y - (f x+f y)/2| ≤ δ*dist x y)
    {t : Triple} (hg : t ∈ triples Z.X) :
    |faceTest Z N v f t - Z.ε * endFlux Z (tangent v f) t| ≤ 12*δ*Z.ε^2 := by
  rcases t with ⟨a,b,c⟩
  have h := (mem_triples.mp hg).1
  rw [face_eq hf hz h v,abs_mul,abs_of_pos Z.pos]
  obtain ⟨ha,hb,hc⟩ := h.2.2.2.2
  apply (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (residue_le hv ha hd hr ht) (residue_le hv hb hd hr ht))) (residue_le hv hc hd hr ht)))
    Z.pos.le).trans_eq
  ring

end PlanarLJ.Cap.Count
