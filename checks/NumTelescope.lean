import NumBox
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- A finite square and the fourth-power telescoping bound suffice.
No special function or tabulation of representation numbers is used. -/
theorem box_tail {B : Bulk ℝ} (hb : B.correct) {m : ℕ} (hm : 22 ≤ m)
    {c z : ℝ} {q : ℕ} (hq : (q = 3 ∧ c = 1) ∨ (q = 6 ∧ c = 10000000))
    (hz : limit (Zsum B.b q) z) :
    Zsum B.b q m ≤ z ∧ c*z ≤ c*Zsum B.b q m + 16/(m:ℝ)^4 := by
  have hq' : q = 3 ∨ q = 6 := hq.imp And.left And.left
  refine ⟨(Zinterval hb.2.1 hq' hz m).1,?_⟩
  apply le_of_tendsto ((limit_iff.mp hz).const_mul c)
  filter_upwards [eventually_ge_atTop m] with n hn
  suffices c*Zsum B.b q n + 16/(n:ℝ)^4 ≤ c*Zsum B.b q m + 16/(m:ℝ)^4 from
    (le_add_of_nonneg_right (by positivity)).trans this
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hu := sumUpperScaled (shell B.b k) (fun p => c*zterm q p) (natR (k+1)^6)
      8 (tightPoint hb.2.1 (hm.trans hk) hq)
    rw [shellLength,natR_real,natR_real,sum_mul] at hu
    push_cast at hu
    have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have ht := fourthTelescope hp hu
    have he : Zsum B.b q (k+1) = vsum (shell B.b k) (zterm q) + Zsum B.b q k := by
      unfold Zsum
      rw [latticeBox,appendSum]
    rw [he,Nat.cast_succ]
    linarith only [ih,ht]

end Interpolation

end PlanarLJ.Spectral
