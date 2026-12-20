import CapAnchor
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ}

/-- Physical squared-distance normalization. The shift is present only on the short band. -/
def direct (B : Bulk ℝ) (H : ℝ → ℝ) (κ shift s : ℝ) :=
  Real.exp (κ*s) * (shift + lj (alpha B) s - H s)

/-- Interface to the localization argument. W is the physical spectral
density in squared frequency. SpecBridge derives these properties from
the transform, the undifferentiated lattice sum and local enclosures. -/
structure KernelData (B : Bulk ℝ) where
  H : ℝ → ℝ
  W : ℝ → ℝ
  decay : ℝ
  decay_pos : 0 ≤ decay
  tail : ∀ s : ℝ, 0 < s → |H s| * s^3 ≤ decay
  integrable : Integrable (fun ξ => W (norm2 (ξ : Pt))) volume
  transform : ∀ x y : Pt, cosineKernel (fun ξ => W (norm2 ξ)) x y = H (d2 x y)
  endpoints : B.correct → W 0 = 0 ∧ H 0 = -2*eStar B-6*Dcost
  dual : ∀ s, 0 < s → 0 ≤ W s
  short : ∀ s, (855/1000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 →
    36*penal Real.sqrt s ≤ Dcost + lj (alpha B) s - H s
  overlap : ∀ s, (12091/10000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 →
    -penal Real.sqrt (s/2) ≤ lj (alpha B) s - H s
  far : ∀ s, (131/100:ℝ)^2 ≤ s → H s ≤ lj (alpha B) s

namespace KernelData
variable (J : KernelData B)

def density (ξ : Pt) := J.W (norm2 ξ)

def kernel (x y : Pt) := J.H (d2 x y)

theorem density_nonneg (hb : B.correct) (ξ : Pt) : 0 ≤ J.density ξ := by
  have h : 0 ≤ norm2 ξ := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases h.eq_or_lt with he | ht
  · rw [density,← he,(J.endpoints hb).1]
  exact J.dual _ ht

theorem positive (hb : B.correct) (X : Config ℝ) (f : Pt → ℝ) :
    0 ≤ quadratic X J.kernel f := by
  have h := cosine_positive J.integrable (Filter.Eventually.of_forall (J.density_nonneg hb)) X f
  have eq : (fun x y => f x * f y * cosineKernel (fun ξ => J.W (norm2 ξ)) x y) =
      (fun x y => J.kernel x y * f x * f y) := by
    funext x y
    rw [J.transform,kernel]
    ring
  rw [eq] at h
  exact h

private theorem real_pair {x y : Pt} (h : 0 < d2 x y) :
    pair B x y = lj (alpha B) (d2 x y) := by
  have hn : x ≠ y := by
    rintro rfl
    simp [d2,csub,norm2,dot] at h
  rw [pair, if_neg hn]

def comparison (hb : B.correct) : Comparison B Real.sqrt where
  K := J.kernel
  positive := by
    intro X _
    simpa [quadratic,total,total2] using J.positive hb X (fun _ => 1)
  diagonal := by
    intro x
    simpa [kernel,d2,csub,norm2,dot] using (J.endpoints hb).2
  first := by
    intro x y h h'
    unfold PlanarLJ.Analysis.short at h'
    rw [real_pair (by linarith : 0 < d2 x y)]
    exact J.short _ (by linarith) (by linarith)
  nextBand := by
    intro x y h h'
    unfold PlanarLJ.Analysis.short at h'
    rw [real_pair (by linarith : 0 < d2 x y)]
    exact J.overlap _ (by linarith) (by linarith)
  far := by
    intro x y h
    rw [real_pair (by linarith : 0 < d2 x y)]
    exact J.far _ (by linarith)

end KernelData
end PlanarLJ.Cap
