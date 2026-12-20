import CapEdit
import CapAlign
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer}
  {z : Pt → Pt} {g : Pt → ℝ} {φ : Pt → ℝ}

theorem component_edit {V W : Config ℝ} {n : ℕ} (N : ℕ) (p : Pt)
    (he : Edits B V W n) (hg : Integrable g)
    (hφ : φ origin = 0) (hv : ∀ u : Pt, |φ u| ≤ ‖asComplex u‖) :
    separation (φ ∘ label Real.sqrt N p V) g ≤
      separation (φ ∘ label Real.sqrt N p W) g + 64*(n:ℝ)/(N:ℝ) := by
  apply edits_test he N (fun Z => separation (φ ∘ label Real.sqrt N p Z) g)
  intro a U T hs
  apply single_site_test hs N p (fun Z x => |φ (label Real.sqrt N p Z x) - g x|)
    (fun Z => ((tag_integrable N p Z _ hφ hv).sub hg).abs)
  · intro x
    let y := φ (label Real.sqrt N p U x)
    let t := φ (label Real.sqrt N p T x)
    have ha : |y| ≤ 1 := (hv _).trans (label_bound _ _ _ _)
    have hb : |t| ≤ 1 := (hv _).trans (label_bound _ _ _ _)
    have hd : |y-t| ≤ 2 := (abs_sub _ _).trans (by linarith only [ha,hb])
    exact (abs_sub_le y t (g x)).trans (by linarith only [hd])
  intro x hx
  rw [hx]

/-- Componentwise strong convergence for the original, unmodified
ground states. The same translations and the same subsequence work. -/
theorem raw_convergence (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hi : Increasing h) (hp : Prepared B X h Y)
    (hc : Converges (tags h Y) z) :
    Converges (fun j => label Real.sqrt (h j) (Y j).p (X (h j))) z := by
  have tr (φ : Pt → ℝ) (hφ : φ origin = 0) (hv : ∀ u : Pt, |φ u| ≤ ‖asComplex u‖)
      (hg : Integrable (φ ∘ z))
      (ha : Tendsto (fun j => separation (φ ∘ tags h Y j) (φ ∘ z)) atTop (𝓝 0)) :=
    hp.transfer hb hm hx hi
      (fun j V => separation (φ ∘ label Real.sqrt (h j) (Y j).p V) (φ ∘ z))
      (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun j _ _ _ he => component_edit (h j) (Y j).p he hg hφ hv) ha
  exact ⟨hc.regular,tr Prod.fst rfl (fun u => Complex.abs_re_le_norm (asComplex u))
    hc.regular.fst hc.first,tr Prod.snd rfl (fun u => Complex.abs_im_le_norm (asComplex u))
    hc.regular.snd hc.second⟩

end Smooth

end PlanarLJ.Cap
