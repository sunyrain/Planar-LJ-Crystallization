import CapKernel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ}
/-- One discrete dyadic estimate serves both the polarization error in
localization and the cost of disregarding distant partners at a seam. -/
private theorem shell {x : Pt} {C : ℝ} (hc : 0 ≤ C) {f : Pt → ℝ}
    {m : ℕ} (hm : 0 < m) {Y : Config ℝ} (hy : Y.length ≤ 36*m*m)
    (hf : ∀ y ∈ Y, 0 ≤ f y ∧ f y * (d2 x y)^2 ≤ C)
    (hd : ∀ y ∈ Y, ((m:ℝ)/2)^2 ≤ d2 x y) :
    (m:ℝ)^2 * vsum Y f ≤ 576*C := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := sumUpperScaled Y f ((m:ℝ)^4) (16*C) (by
    intro y hy'
    obtain ⟨hn,hc'⟩ := hf y hy'
    have h₁ := pow_le_pow_left₀ (sq_nonneg _) (hd y hy') 2
    linarith only [hc',mul_le_mul_of_nonneg_left h₁ hn])
  rw [natR_real] at h
  have hlen : (Y.length:ℝ) ≤ 36*m*m := by exact_mod_cast hy
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm')
  linarith only [h,mul_le_mul_of_nonneg_left hlen hc]

private theorem tail_aux {x : Pt} {C : ℝ} (hc : 0 ≤ C) {f : Pt → ℝ}
    (fuel m : ℕ) (hm : 0 < m) (Y : Config ℝ) (hs : PlanarLJ.Analysis.Sep (1/2) Y)
    (hcard : Y.length ≤ 2^fuel*m)
    (hf : ∀ y ∈ Y, 0 ≤ f y ∧ f y * (d2 x y)^2 ≤ C)
    (hd : ∀ y ∈ Y, ((m:ℝ)/2)^2 ≤ d2 x y) :
    (m:ℝ)^2 * vsum Y f ≤ 768*C := by
  induction fuel generalizing m Y with
  | zero =>
    simp only [pow_zero,one_mul] at hcard
    have ha := Nat.mul_le_mul_left m hm
    apply (shell hc hm (hcard.trans (by nlinarith)) hf hd).trans
    linarith
  | succ n ih =>
    obtain ⟨W,Z,hp,hw,hz⟩ := PlanarLJ.Analysis.partition Y
      (fun y => d2 x y ≤ (((2*m:ℕ):ℝ)/2)^2)
    obtain ⟨sw,sz,hwy,hzy⟩ := sepPart hs hp
    have hn := countDisk (by norm_num : (0:ℝ) < 1/2) sw x (2*m) (by omega)
      (by intro y hy; rw [natR_real,mul_one_div]; exact hw y hy)
    have hW := shell hc hm (Y := W) (by nlinarith)
      (fun y hy => hf y (hwy y hy)) (fun y hy => hd y (hwy y hy))
    have hZ := ih (2*m) (by omega) Z sz (by
      have hl := lengthPart hp
      rw [pow_succ,Nat.mul_assoc] at hcard
      omega) (fun y hy => hf y (hzy y hy)) (fun y hy => (lt_of_not_ge (hz y hy)).le)
    push_cast at hZ
    rw [vsumPerm hp,appendSum]
    linarith only [hW,hZ]

theorem moment_tail {x : Pt} {C : ℝ} (hc : 0 ≤ C) {f : Pt → ℝ}
    {m : ℕ} (hm : 0 < m) {Y : Config ℝ} (hs : PlanarLJ.Analysis.Sep (1/2) Y)
    (hf : ∀ y ∈ Y, 0 ≤ f y ∧ f y * (d2 x y)^2 ≤ C)
    (hd : ∀ y ∈ Y, ((m:ℝ)/2)^2 ≤ d2 x y) :
    (m:ℝ)^2 * vsum Y f ≤ 768*C := by
  exact tail_aux hc Y.length m hm Y hs
    (le_trans (Nat.lt_two_pow_self (n := Y.length)).le (Nat.le_mul_of_pos_right _ hm)) hf hd

theorem kernel_moment (J : KernelData B) (x : Pt) {Y : Config ℝ}
    (hs : PlanarLJ.Analysis.Sep (1/2) Y) (hx : x ∈ Y) :
    vsum Y (fun y => |J.kernel x y| * d2 x y) ≤ 768*J.decay := by
  obtain ⟨W,Z,hp,hw,hz⟩ := PlanarLJ.Analysis.partition Y (fun y => x ≠ y)
  obtain ⟨sw,_,hwy,_⟩ := sepPart hs hp
  let f := fun y => |J.kernel x y| * d2 x y
  have he : vsum Z f = 0 := by
    rw [← sum_zero Z]
    apply vsumCongr
    intro y hy
    have h := not_ne_iff.mp (hz y hy)
    simp [f,← h,d2,norm2,dot,csub]
  change vsum Y f ≤ _
  rw [vsumPerm hp,appendSum,he,add_zero]
  have h := moment_tail J.decay_pos (f := f) (x := x) (m := 1) (by decide) sw (by
    intro y hy
    have hpos := squarePos x y (hw y hy)
    have ht := J.tail _ hpos
    unfold f KernelData.kernel
    exact ⟨by positivity,by linarith only [ht]⟩) (by
      intro y hy
      linarith only [hs.2 x hx y (hwy y hy) (hw y hy)])
  simpa using h

/-- All partners on the opposite side are counted with absolute value.
The cutoff m/2 is in atomic coordinates. -/
theorem seam_tail (hb : B.correct) (x : Pt) {Y : Config ℝ}
    (hs : PlanarLJ.Analysis.Sep (1/2) Y) {m : ℕ} (hm : 2 ≤ m)
    (hd : ∀ y ∈ Y, ((m:ℝ)/2)^2 ≤ d2 x y) :
    (m:ℝ)^4 * vsum Y (fun y => |pair B x y|) ≤ 24576 := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  let f := fun y => |pair B x y| * d2 x y
  have h := moment_tail (by norm_num : (0:ℝ) ≤ 8) (f := f) (by omega : 0 < m) hs (by
    intro y hy
    have ht : 1 ≤ d2 x y := by nlinarith [hd y hy]
    have ht' : 0 < d2 x y := by linarith
    have hn : x ≠ y := by
      rintro rfl
      norm_num [d2,csub,norm2,dot] at ht
    have ha := coeffPoly B x y hn
    have h0 := coeffPos hb x y
    have hu := alphaTwo hb
    have hc : coeff B x y ≤ 2 := by
      have hi := one_le_pow₀ ht (n := 3)
      nlinarith only [ha,hu,mul_le_mul_of_nonneg_left hi h0]
    unfold f
    refine ⟨by positivity,?_⟩
    rw [pairCoeff, mul_assoc,← pow_succ',← abs_of_pos (pow_pos ht' 3),← abs_mul, abs_le]
    constructor <;> linarith only [ha,hu,mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ coeff B x y * d2 x y ^ 3),mul_nonneg (sq_nonneg (coeff B x y)) (pow_pos ht' 3).le,
      alphaPositive B hb]) hd
  have hh := sumCompare Y (fun y => ((m:ℝ)/2)^2 * |pair B x y|) f (by
    intro y hy
    dsimp only
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hd y hy) (abs_nonneg _))
  rw [sum_mul] at hh
  linarith only [h,mul_le_mul_of_nonneg_left hh (sq_nonneg (m:ℝ))]

end PlanarLJ.Cap
