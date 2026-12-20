import SignJetB
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def normGrid (z : BallC) := BallR.grid z.normSq.upperRoot
def normGridB (z : BallC) := BallR.exactGrid z.normSq.upperRoot

def capTerm (B : Bulk ℝ) (b flip fast : Bool) (i : ℤ) (j : ℕ) (s : ℝ) :=
  normGrid (amplitudeB b flip fast i) * normGrid (exponentB flip fast i)^j *
    Real.exp ((exponent B flip fast i).re*s)

def capTermB (b flip fast : Bool) (i : ℤ) (j : ℕ) (c : BallR) :=
  let z := exponentB flip fast i
  ((normGridB (amplitudeB b flip fast i)).mul ((normGridB z).power j)).mul (z.re.mul c).exp

def capPart (B : Bulk ℝ) (b flip fast : Bool) (j : ℕ) (s : ℝ) :=
  ∑ i : Mode, capTerm B b flip fast i j s

def capPartB (b flip fast : Bool) (j : ℕ) (c : BallR) :=
  foldR freqs fun i => capTermB b flip fast i j c

def trigBoundB (b cut : Bool) (j : ℕ) (c : BallR) :=
  fourParts cut (fun m f => capPartB b m f j c)

variable {B : Bulk ℝ} {s x : ℝ} {c : BallR}

theorem capTerm_ok (hb : B.correct) (b m f : Bool) {i : ℤ} (hi : i ∈ modes)
    (j : ℕ) (hs : |s| ≤ 30) (hc : c.Holds s) :
    (capTermB b m f i j c).Holds (capTerm B b m f i j s) := by
  have hz := exponent_ok hb m f hi
  have hu : |(exponent B m f i).re*s| ≤ 512 := by
    rw [abs_mul]
    exact (mul_le_mul ((Complex.abs_re_le_norm _).trans (exponent_range hb m f hi).1)
      hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ((BallR.grid_ok _).mul ((BallR.grid_ok _).power _)).mul ((hz.re.mul hc).exp hu)

theorem capTerm_bound (hb : B.correct) (b m f : Bool) {i : ℤ} (hi : i ∈ modes)
    (j : ℕ) (hx : s ≤ x) : |trialTerm B b m f i j x| ≤ capTerm B b m f i j s := by
  rw [trialTerm_eq]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_exp,Complex.re_mul_ofReal]
  have ha := BallR.norm_upper (amplitude_ok hb b m f hi)
  have hz := BallR.norm_upper (exponent_ok hb m f hi)
  have hu := (mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg _) j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz j) (BallR.grid_nonneg _))
  exact mul_le_mul hu (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx (exponent_range hb m f hi).2)) (Real.exp_pos _).le
      (mul_nonneg (BallR.grid_nonneg _) (pow_nonneg (BallR.grid_nonneg _) _))

theorem capPart_ok (hb : B.correct) (b m f : Bool) (j : ℕ) (hs : |s| ≤ 30)
    (hc : c.Holds s) : (capPartB b m f j c).Holds (capPart B b m f j s) :=
  sum_modes_real _ (fun i => capTerm B b m f i j s)
    (fun _ hi => capTerm_ok hb b m f hi j hs hc)

theorem capPart_bound (hb : B.correct) (b m f : Bool) (j : ℕ) (hx : s ≤ x) :
    |trialPart B b m f j x| ≤ capPart B b m f j s :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => capTerm_bound hb b m f i.2 j hx)

theorem trigBound_ok (hb : B.correct) (b cut : Bool) (j : ℕ) (hs : |s| ≤ 30)
    (hx : s ≤ x) (hc : c.Holds s) :
    |trigModel B b cut j x| ≤ BallR.grid (trigBoundB b cut j c).mag := by
  have hu : (if cut then BallR.constant 0 else capPartB b false false j c).Holds
      (if cut then 0 else capPart B b false false j s) := by
    split
    · exact BallR.zero
    exact capPart_ok hb _ _ _ _ hs hc
  have he := ((capPart_ok hb b false true j hs hc).add hu).add
    ((capPart_ok hb b true true j hs hc).add (capPart_ok hb b true false j hs hc))
  apply le_trans _ (BallR.upper he)
  rw [trigModel,abs_mul,abs_neg,Laplace.sign_abs,one_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (capPart_bound hb _ _ _ _ hx) ?_)) ((abs_add_le _ _).trans
    (add_le_add (capPart_bound hb _ _ _ _ hx) (capPart_bound hb _ _ _ _ hx))))
  split
  · simp
  exact capPart_bound hb _ _ _ _ hx

end Interpolation

end PlanarLJ.Spectral
