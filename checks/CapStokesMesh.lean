import CapStokesForms
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Stokes

open Classical Push

variable {B : Bulk ℝ} {J : KernelData B} {X : Config ℝ} {M : Mesh} {g : Piece}
  {f : Pt → ℝ} {R : ℝ}

private theorem bad_current (h : g.Shape) (hx : ¬g.Good)
    {w : Pt → Pt → ℂ} (hw : ∀ a b, ‖w a b‖ ≤ 2*R) :
    ‖g.current w‖ ≤ R * 1200 * g.mass := by
  have hr : 0 ≤ R := by linarith only [hw 0 0,norm_nonneg (w 0 0)]
  have hc (q : Piece) (hh : 1/200 ≤ q.mass) : 6*R ≤ R*1200*q.mass := by
    linarith only [mul_le_mul_of_nonneg_left hh hr]
  cases g with
  | face a b c α β γ =>
    refine le_trans ?_ (hc _ (bad_mass h hx))
    rw [Piece.current]
    linarith only [hw a b,hw b c,hw c a,norm_add_le (w a b) (w b c),
      norm_add_le (w a b + w b c) (w c a)]
  | side a b α β =>
    have he := Piece.side_mass (a:=a) (b:=b) h.2.2.2
    refine le_trans ?_ (hc _ ?_)
    · rw [Piece.current]; linarith only [hr,hw a b]
    unfold Dcost at he
    linarith only [he,toll_nonneg a b]
  | hull a b c α =>
    have he := Piece.hull_mass (a:=a) (b:=b) (c:=c) h
    refine le_trans ?_ (hc _ ?_)
    · rw [Piece.current,norm_mul,norm_inv,Complex.norm_two]
      linarith only [hr,hw a b,hw c a,norm_add_le (w a b) (w c a)]
    unfold Dcost at he
    linarith only [he,toll_nonneg a b,toll_nonneg c a]
  | lone a α =>
    rw [Piece.current,norm_zero]
    exact mul_nonneg (by positivity) (Piece.mass_nonneg h)

private theorem current_gap (hs : Loose X) (h : g.Shape) (hg : g.OnMesh X)
    (hf : Test f) (hu : ∀ x, |f x| ≤ R) (minus : Bool) (N : ℕ) (p : Pt) :
    ‖(if g.Good then fitted X minus N p f g.triple else 0) -
        g.current (weighted X minus N p f)‖ ≤
      scaleN N * R * 1200 * g.mass := by
  by_cases hx : g.Good
  · rw [if_pos hx]
    cases g with
    | face a b c α β γ =>
      rw [Piece.current,Piece.triple,good_mass h hx]
      apply (fitted_agrees hs (hx.isTriple hg) hf hu minus N p).trans
      have hr := mul_nonneg (scaleN_nonneg N) ((abs_nonneg _).trans (hu a))
      simp only [Piece.triple]
      linarith only [mul_nonneg hr (strain_nonneg (a,b,c))]
    | side | hull | lone => contradiction
  rw [if_neg hx,zero_sub,norm_neg]
  exact bad_current h hx (weighted_bound hu X minus N p)

/-- All the unmatched edges are priced by the actual mesh mass. The
bound uses only the uniform norm of the test function, with no modulus
of continuity and no dependence on the number of mesh pieces. -/
theorem fitted_bound (H : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hb : B.correct) (hm : Margin J) (hf : Test f)
    (hu : ∀ x, |f x| ≤ R) (minus : Bool) (N : ℕ) (p : Pt) :
    ‖∑ t ∈ triples X, fitted X minus N p f t‖ ≤
      1200 * (scaleN N * delta B X) * R := by
  have hc := H.closed (weighted_cut X minus N p f) (weighted_odd X minus N p f)
  have hr := (abs_nonneg _).trans (hu 0)
  have hn' := scaleN_nonneg N
  rw [← sub_zero (∑ t ∈ triples X, fitted X minus N p f t),← hc,
    ← H.good_sum hn hs hp (fitted X minus N p f),Drawing.goodSlots,Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h := Drawing.total_le (H.drawing hn hs) hb hm hn hs
  calc
    _ ≤ ∑ i, scaleN N * R * 1200 * ((M.draw X).part i).mass := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁,h₂⟩ := H.shapes (M.pieces.get_mem i)
      exact current_gap hs h₁ h₂ hf hu minus N p
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ scaleN N * R * 1200 by positivity)]

/-- The same mass bound already pays for the total strain, without
the use of the separate estimate for edited configurations. -/
theorem strain_cost (H : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hb : B.correct) (hm : Margin J) :
    18 * ∑ t ∈ triples X, strain t ≤ delta B X := by
  apply le_trans _ (Drawing.total_le (H.drawing hn hs) hb hm hn hs)
  rw [← H.good_sum hn hs hp strain,Drawing.goodSlots,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := (H.drawing hn hs).shape i
  generalize (M.draw X).part i = g at hh ⊢
  split
  · rename_i h
    cases g with
    | face => exact (good_mass hh h).symm.le
    | side | hull | lone => contradiction
  rw [mul_zero]
  exact Piece.mass_nonneg hh

end Stokes

end PlanarLJ.Cap
