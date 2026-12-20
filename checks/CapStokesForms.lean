import CapStokesChart
import CapStokesSum
import CapPushGood
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Stokes

open Classical Push

variable {X : Config ℝ} {a b c p : Pt} {N : ℕ} {f : Pt → ℝ} {R : ℝ}

def scaleN (N : ℕ) := 1/√(N:ℝ)

theorem scaleN_nonneg (N : ℕ) : 0 ≤ scaleN N := by unfold scaleN; positivity

def cell (N : ℕ) (p : Pt) (t : Triple) := openFace N p t.1 t.2.1 t.2.2

def moment (N : ℕ) (p : Pt) (f : Pt → ℝ) (t : Triple) (L : ℂ × ℂ) : ℂ :=
  ((∫ x in cell N p t, diff e₁ f x : ℝ):ℂ) * L.2 -
    ((∫ x in cell N p t, diff e₂ f x : ℝ):ℂ) * L.1

def weight (N : ℕ) (p : Pt) (f : Pt → ℝ) (a b : Pt) :=
  scaleN N * edgeAvg f (relocate Real.sqrt N p a) (relocate Real.sqrt N p b)

theorem weight_bound (hf : ∀ x, |f x| ≤ R) (N : ℕ) (p a b : Pt) :
    |weight N p f a b| ≤ scaleN N * R := by
  rw [weight,abs_mul,abs_of_nonneg (scaleN_nonneg N)]
  exact mul_le_mul_of_nonneg_left (edgeAvg_bound hf _ _) (scaleN_nonneg N)

theorem form_identity (hg : GoodTriple X a b c) (hf : Test f) (N : ℕ) (p : Pt)
    (L : ℂ × ℂ) :
    moment N p f (a,b,c) L =
      weight N p f a b * Flux.evalForm L (Push.vec a b) +
      weight N p f b c * Flux.evalForm L (Push.vec b c) +
      weight N p f c a * Flux.evalForm L (Push.vec c a) := by
  by_cases hn : 0 < N
  · have ht : 0 < turn (relocate Real.sqrt N p a) (relocate Real.sqrt N p b)
        (relocate Real.sqrt N p c) := by
      rw [turn_relocate]
      exact div_pos hg.2.2.2.1 (by positivity)
    obtain ⟨h₁,h₂⟩ := triangle ht hf
    unfold moment cell openFace
    rw [h₁,h₂]
    simp only [weight,scaleN,Flux.evalForm,Push.vec,Push.asComplex,
      Complex.sub_re,Complex.sub_im,relocate,csub,scale,natR_real,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
    ring
  have he : cell N p (a,b,c) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hn (face_index (t := (a,b,c)) hx)
  rw [moment,he]
  simp [weight,scaleN,show N = 0 by omega]

private theorem prescribed_bound (X : Config ℝ) (minus : Bool) (h : bond a b) :
    ‖prescribed X minus a b‖ ≤ 2 := by
  have hu := bond_upper h
  have hl : 98/100 ≤ len a b := by
    nlinarith only [len_sq a b,h.1,show 0 ≤ len a b from Real.sqrt_nonneg _]
  cases minus
  · change ‖seventh a b‖ ≤ 2
    rw [seventh,norm_pow,← len_complex]
    exact (pow_le_pow_left₀ (by linarith) hu 7).trans (by norm_num)
  change ‖edgeFlux X a b‖ ≤ 2
  rw [edgeFlux_bond X h,Flux.shortFlux_norm,Flux.dev,← len_complex]
  have hc := (Flux.short_bounds (r := len a b) (by linarith) (by linarith)).1.trans
    (min_le_left _ _)
  have he : Flux.score (len a b) ≤ 1/10 := by
    rw [Flux.score,if_pos (by linarith : len a b < 131/100),
      if_neg (by linarith : ¬len a b < 93/100),← mul_div_assoc,
      div_le_iff₀ (pow_pos (by linarith) 8)]
    nlinarith only [pow_le_pow_left₀ (by norm_num) hl 8,hl,hu]
  linarith only [hc,he]

/-- Only bonds enter the cancellation. Suppressing all other edges
retains exact oddness and gives a uniform bound on the bad pieces. -/
def weighted (X : Config ℝ) (minus : Bool) (N : ℕ) (p : Pt) (f : Pt → ℝ) (a b : Pt) : ℂ :=
  if bond a b then weight N p f a b * prescribed X minus a b else 0

theorem weighted_odd (X : Config ℝ) (minus : Bool) (N : ℕ) (p : Pt) (f : Pt → ℝ) :
    OddRule (weighted X minus N p f) := by
  intro a b
  have he : bond b a ↔ bond a b := by simp only [bond,distSymm b a]
  simp only [weighted,he,weight,edgeAvg_rev f (relocate Real.sqrt N p a) (relocate Real.sqrt N p b),
    prescribed_neg X minus a b,mul_neg]
  split <;> simp

theorem weighted_cut (X : Config ℝ) (minus : Bool) (N : ℕ) (p : Pt) (f : Pt → ℝ) :
    Truncated (weighted X minus N p f) := by
  intro a b h
  rw [weighted,if_neg (show ¬bond a b from fun hb => by linarith only [h,bond_upper hb])]

theorem weighted_bound (hf : ∀ x, |f x| ≤ R) (X : Config ℝ) (minus : Bool)
    (N : ℕ) (p a b : Pt) :
    ‖weighted X minus N p f a b‖ ≤ 2 * (scaleN N * R) := by
  have hw := weight_bound hf N p a b
  rw [weighted]
  split
  · rename_i h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (prescribed_bound X minus h) hw (abs_nonneg _) (by norm_num)
  rw [norm_zero]
  linarith only [hw,abs_nonneg (weight N p f a b)]

def fitted (X : Config ℝ) (minus : Bool) (N : ℕ) (p : Pt) (f : Pt → ℝ) (t : Triple) :=
  moment N p f t (localForm X minus t.1 t.2.1 t.2.2)

theorem fitted_agrees (hs : Loose X) (hg : GoodTriple X a b c)
    (hf : Test f) (hu : ∀ x, |f x| ≤ R) (minus : Bool) (N : ℕ) (p : Pt) :
    ‖fitted X minus N p f (a,b,c) - (weighted X minus N p f a b +
      weighted X minus N p f b c + weighted X minus N p f c a)‖ ≤
      scaleN N * R * (104*strain (a,b,c)) := by
  obtain ⟨hu₁,hu₂,_⟩ := localForm_eq hg minus
  obtain ⟨h₁,h₂,h₃⟩ := hg.2.2.2.2
  simp only [fitted,form_identity hg hf,weighted,if_pos h₁,if_pos h₂,if_pos h₃,hu₁,hu₂,
    add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (weight_bound hu N p c a) (localForm_third hs hg minus) (norm_nonneg _)
    (mul_nonneg (scaleN_nonneg N) ((abs_nonneg _).trans (hu c)))

end Stokes

end PlanarLJ.Cap
