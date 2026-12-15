import Recovery

/- The Fourier positivity step needed for the comparison. This file does not
   postulate a kernel. The spectral density and pointwise bounds are parameters. -/
open MeasureTheory Filter Topology Set PlanarLJ.Model PlanarLJ.Analysis
noncomputable section
namespace PlanarLJ.RealCheck

def angle (ξ x : Pt) := 2 * Real.pi * dot ξ x
def wave (w : Pt → ℝ) (x y ξ : Pt) := w ξ * Real.cos (angle ξ x - angle ξ y)
def cosineKernel (w : Pt → ℝ) (x y : Pt) := ∫ ξ, wave w x y ξ

private theorem wave_int {w : Pt → ℝ} (hw : Integrable w volume) (x y : Pt) :
    Integrable (wave w x y) volume := by
  have hc : Continuous (fun ξ => Real.cos (angle ξ x - angle ξ y)) := by
    unfold angle dot
    fun_prop
  apply hw.norm.mono' (hw.1.mul hc.aestronglyMeasurable)
  filter_upwards with ξ
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem vsum_int {f : Pt → Pt → ℝ} (h : ∀ x, Integrable (f x) volume)
    (X : Config ℝ) :
    Integrable (fun ξ => vsum X (fun x => f x ξ)) volume ∧
    (∫ ξ, vsum X (fun x => f x ξ)) = vsum X (fun x => ∫ ξ, f x ξ) := by
  induction X with
  | nil =>
    change Integrable (fun _ : Pt => (0:ℝ)) volume ∧ (∫ _ : Pt, (0:ℝ)) = 0
    simp
  | cons x X ih =>
    refine ⟨(h x).add ih.1,?_⟩
    change (∫ ξ, f x ξ + vsum X (fun z => f z ξ)) = (∫ ξ, f x ξ) + _
    rw [integral_add (h x) ih.1, ih.2]
    rfl

private theorem vsum_linear (X : Config ℝ) (a b : ℝ) (f g : Pt → ℝ) :
    vsum X (fun x => a * f x + b * g x) = a * vsum X f + b * vsum X g := by
  induction X with
  | nil => simp [vsum]
  | cons x X ih =>
    simp only [vsum, List.foldr_cons] at ih ⊢
    rw [ih]
    ring

/-- A sum of two real squares for every frequency, for arbitrary real weights. -/
theorem wave_squares (X : Config ℝ) (a w : Pt → ℝ) (ξ : Pt) :
    total2 X (fun x y => a x * a y * wave w x y ξ) =
      w ξ * ((vsum X (fun x => a x * Real.cos (angle ξ x)))^2 +
             (vsum X (fun x => a x * Real.sin (angle ξ x)))^2) := by
  let c := fun x => a x * Real.cos (angle ξ x)
  let s := fun x => a x * Real.sin (angle ξ x)
  have e (x : Pt) : (fun y => a x * a y * wave w x y ξ) =
       (fun y => (w ξ * c x) * c y + (w ξ * s x) * s y) := by
    funext y
    unfold wave c s
    rw [Real.cos_sub]
    ring
  have inner (x : Pt) : vsum X (fun y => a x * a y * wave w x y ξ) =
      (w ξ * vsum X c) * c x + (w ξ * vsum X s) * s x := by
    rw [e x, vsum_linear]
    ring
  change vsum X (fun x => vsum X (fun y => a x * a y * wave w x y ξ)) =
    w ξ * (vsum X c ^ 2 + vsum X s ^ 2)
  simp_rw [inner]
  rw [vsum_linear]
  ring

theorem cosine_positive {w : Pt → ℝ} (hi : Integrable w volume)
    (hw : ∀ᵐ ξ ∂volume, 0 ≤ w ξ) (X : Config ℝ) (a : Pt → ℝ) :
    0 ≤ total2 X (fun x y => a x * a y * cosineKernel w x y) := by
  let f := fun x y ξ => a x * a y * wave w x y ξ
  have hf (x y : Pt) : Integrable (f x y) volume :=
    (wave_int hi x y).const_mul (a x * a y)
  have h1 (x : Pt) := vsum_int (hf x) X
  have h2 := vsum_int (fun x => (h1 x).1) X
  have e (x : Pt) : (∫ ξ, vsum X (fun y => f x y ξ)) =
      vsum X (fun y => a x * a y * cosineKernel w x y) := by
    rw [(h1 x).2]
    simp only [f, integral_const_mul, cosineKernel]
  have hEq := h2.2
  simp_rw [e] at hEq
  unfold total2
  rw [← hEq]
  apply integral_nonneg_of_ae
  filter_upwards [hw] with ξ hξ
  change 0 ≤ total2 X (fun x y => a x * a y * wave w x y ξ)
  rw [wave_squares]
  exact mul_nonneg hξ (by positivity)

/-- Bounds of (3) written in the squared distance variable, with an actual
nonnegative integrable spectral density in physical coordinates. -/
structure SpectralBounds (B : Bulk ℝ) where
  w : Pt → ℝ
  integrable : Integrable w volume
  nonnegative : ∀ᵐ ξ ∂volume, 0 ≤ w ξ
  mass : (∫ ξ, w ξ) = -2*eStar B-6*Dcost
  left : ∀ x y, (855/1000:ℝ)^2 ≤ d2 x y → d2 x y ≤ (131/100:ℝ)^2 →
    36*penal Real.sqrt (d2 x y) ≤ Dcost+pair B x y-cosineKernel w x y
  middle : ∀ x y, (12091/10000:ℝ)^2 ≤ d2 x y → d2 x y ≤ (131/100:ℝ)^2 →
    -penal Real.sqrt (d2 x y / 2) ≤ pair B x y-cosineKernel w x y
  right : ∀ x y, (131/100:ℝ)^2 ≤ d2 x y → cosineKernel w x y ≤ pair B x y

theorem comparison_of_spectrum {B : Bulk ℝ} (s : SpectralBounds B) :
    Nonempty (Comparison B Real.sqrt) := by
  refine ⟨⟨cosineKernel s.w,?_,?_,?_,?_,?_⟩⟩
  · intro X _
    simpa using cosine_positive s.integrable s.nonnegative X (fun _ => 1)
  · intro x
    simpa [cosineKernel,wave] using s.mass
  · intro x y h h'
    unfold short at h'
    exact s.left x y (by linarith) (by linarith)
  · intro x y h h'
    unfold short at h'
    exact s.middle x y (by linarith) (by linarith)
  · intro x y h
    exact s.right x y (by linarith)

end PlanarLJ.RealCheck
