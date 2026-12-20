import SignChart
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Chart

/-- A successful leaf covers the closed interval, including the midpoint
shared by its children. Both use the original Taylor center. -/
def pass (C : Chart) (j l r : ℕ) : ℕ → Bool
  | 0 => (C.jet (clip l r) j).pos
  | m+1 => (C.jet (clip l r) j).pos ||
      (pass C j l ((l+r)/2) m && pass C j ((l+r)/2) r m)

def green (C : Chart) (j : ℕ) := C.check && pass C j C.l C.r 10

variable {B : Bulk ℝ} {p : ProfileJet} {C : Chart} {s : ℝ}

theorem pass_ok (hb : B.correct) (hp : Tracks B p) (hc : C.check = true)
    (hs : s ∈ Set.Icc (markAt C.l) (markAt C.r))
    {j : ℕ} (hj : j ≤ 2) {l r m : ℕ} (hv : C.pass j l r m = true)
    (hx : s ∈ Set.Icc (markAt l) (markAt r)) : 0 < p C.b false j s := by
  induction m generalizing l r with
  | zero => exact (chart_jet hb hp hc hs j hj (clip_ok hx)).pos hv
  | succ m ih =>
    rw [pass,Bool.or_eq_true,Bool.and_eq_true_iff] at hv
    rcases hv with h | ⟨hl,hr⟩
    · exact (chart_jet hb hp hc hs j hj (clip_ok hx)).pos h
    rcases le_total s (markAt ((l+r)/2)) with h | h
    · exact ih hl ⟨hx.1,h⟩
    exact ih hr ⟨h,hx.2⟩

theorem green_ok (hb : B.correct) (hp : Tracks B p)
    {j : ℕ} (hj : j ≤ 2) (hv : C.green j = true)
    (hs : s ∈ Set.Icc (markAt C.l) (markAt C.r)) : 0 < p C.b false j s := by
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp hv
  exact pass_ok hb hp hc hs hj hv hs

end Chart

end Interpolation

end PlanarLJ.Spectral
