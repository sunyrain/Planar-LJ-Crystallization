import InterpMatrix
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

theorem moments_smooth (h : Admissible μ a z) (k : Sector μ z) (m j : ℕ) :
    ContDiffOn ℝ m (moment μ a z j) (Set.Ioi 0) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hs => (moment_diff h k j hs).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun _ hs => (moment_diff h k j hs).differentiableAt.differentiableWithinAt,
      by simp, (ih (j+1)).congr ?_⟩
    exact fun _ hs => (moment_diff h k j hs).deriv

def Regular (f : ℝ → ℝ) := ContDiffOn ℝ 2 f (Set.Ioi 0)

theorem regular_values (h : Admissible μ a z) (k : Sector μ z) :
    Regular (values μ a z) := by
  simpa only [Regular,Nat.cast_ofNat,moment_zero] using moments_smooth h k 2 0

theorem regular_dual (h : Admissible μ a z) (k : Sector μ z) {b : ℝ} (hb : 0 < b) :
    Regular (values μ (dualAmp b a z) (partner b ∘ z)) :=
  regular_values (h.dual k hb) (k.dual hb h.pos)

variable {f : ℝ → ℝ} {s : ℝ} {B : Bulk ℝ}

theorem Regular.diff (h : Regular f) (hs : 0 < s) : DifferentiableAt ℝ f s :=
  (ContDiffOn.differentiableOn h (by norm_num)).differentiableAt (lt_mem_nhds hs)

theorem Regular.twice (h : Regular f) (hs : 0 < s) : Twice f s := by
  have he : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
    ContDiffOn.deriv_of_isOpen h isOpen_Ioi (by norm_num)
  exact ⟨(h.diff hs).hasDerivAt,
    ((he.differentiableOn le_rfl).differentiableAt (lt_mem_nhds hs)).hasDerivAt⟩

theorem reg_lj (a : ℝ) : Regular (lj a) := by
  have h : Regular (fun s => a/s^3) := by
    apply ContDiffOn.div contDiffOn_const (contDiffOn_id.pow 3)
    intro s hs
    exact pow_ne_zero 3 (ne_of_gt hs)
  unfold lj Regular at *
  exact (h.pow 2).sub (contDiffOn_const.mul h)

theorem reg_real (hb : B.correct) : Regular (baseH B) :=
  regular_values (small_admissible hb) (small_sector hb)

theorem reg_spec (hb : B.correct) : Regular (baseV B) :=
  regular_dual (small_admissible hb) (small_sector hb) hb.1

theorem reg_band (F : Frequencies) : Regular F.U :=
  regular_values F.admissible F.sector

theorem reg_transform (F : Frequencies) (hb : B.correct) : Regular (F.V B.b) :=
  regular_dual F.admissible F.sector hb.1

theorem reg_raw (hb : B.correct) (b : Bool) (n : ℤ) : Regular (raw B b n) := by
  cases b
  · exact ContDiffOn.sub (ContDiffOn.add contDiffOn_const (reg_lj _)) (reg_real hb)
  · exact ContDiffOn.neg (reg_spec hb)

theorem reg_direct (K : Kernel) (hb : B.correct) (q : ℝ) :
    Regular (direct B (K.H B) rate q) :=
  ContDiffOn.mul (ContDiffOn.exp (contDiffOn_const.mul contDiffOn_id))
    (ContDiffOn.sub (ContDiffOn.add contDiffOn_const (reg_lj _))
      (ContDiffOn.add (ContDiffOn.add (reg_real hb) (reg_band _)) (reg_transform _ hb)))

theorem reg_weighted (K : Kernel) (hb : B.correct) : Regular (weightedDual (K.V B)) :=
  ContDiffOn.mul (ContDiffOn.exp (contDiffOn_const.mul contDiffOn_id))
    (ContDiffOn.add (ContDiffOn.add (reg_spec hb) (reg_transform _ hb)) (reg_band _))

end Interpolation

end PlanarLJ.Spectral
