import CapWindowLabel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth Rim

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ}
  {Y : ℕ → Layer} {v : ℝ} {e : Pt}

/-- For each fixed atomic window one threshold works for every
target orientation. The sole exceptional region of positive area
is a neighbourhood of the finitely many failed stars. -/
theorem Window.fixed_windows (hy : Confined B h Y v) (hb : B.correct) (hm : Margin J)
    (m : ℕ) (he : unit e) : WindowsMatch B Y (tags h Y) m e (Window.cutoff m) := by
  intro d hd
  filter_upwards [hy.control,
    Window.good_area hy hb hm (Window.tolerance_pos m) (Window.radius_pos m) d hd] with j hc hh
  obtain ⟨M,hM,hf,hd',hr⟩ := hh
  refine ⟨M,hM,hf,hd',?_⟩
  filter_upwards [hr,Window.off_lines (Y j)] with x hx hu
  exact fun hx' => Window.window_at hb he hc.2.1 hc.1 hu (hx hx')

theorem Confined.windows (hy : Confined B h Y v) (hb : B.correct) (hm : Margin J)
    (m : ℕ) (he : unit e) : ∃ δ > 0, WindowsMatch B Y (tags h Y) m e δ :=
  ⟨_,Window.cutoff_pos m,Window.fixed_windows hy hb hm m he⟩

end PlanarLJ.Cap
