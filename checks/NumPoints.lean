import NumTable
import NumWaves
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

theorem sum_modes_real (f : ℤ → BallR) (g : ℤ → ℝ)
    (h : ∀ i ∈ modes, (f i).Holds (g i)) :
    (foldR freqs f).Holds (∑ i : Mode, g i) := by
  rw [Finset.sum_coe_sort,← freqs_set]
  exact foldR_sum freqs_ok f g (by rwa [freqs_set])

namespace Hints

def waveNorm (c : ℕ) (j : ℤ) := (mode c j).normSq.upperRoot

def pointSum (fast : Bool) (c : ℕ) :=
  foldR freqs fun j => (BallR.exactGrid (waveNorm c j)).mul
    (BallR.exactGrid (pointMax fast j))

def pointsLimit (fast : Bool) :=
  if fast then BallR.frac 7 (10^15) else BallR.frac 127 (10^9)

def pointCheck (c : ℕ) := (pointsLimit (c != 22)).above (pointSum (c != 22) c)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
theorem points_checked : (List.range 23).all pointCheck = true := by decide +kernel

def pointCap (fast : Bool) := if fast then fastCap else 1.27/10^7

theorem pointCap_ok (fast : Bool) : (pointsLimit fast).Holds (pointCap fast) := by
  cases fast <;> norm_num [pointsLimit,pointCap,fastCap,BallR.Holds,BallR.frac,BallR.scale]

theorem points_limit {c : ℕ} (hc : c < 23) :
    (∑ j : Mode, BallR.grid (waveNorm c j) * BallR.grid (pointMax (c != 22) j)) ≤
      pointCap (c != 22) := by
  have he := List.all_eq_true.mp points_checked c (List.mem_range.mpr hc)
  exact (sum_modes_real (fun j => (BallR.exactGrid (waveNorm c j)).mul
    (BallR.exactGrid (pointMax (c != 22) j))) (fun j => BallR.grid (waveNorm c j) *
      BallR.grid (pointMax (c != 22) j)) (fun _ _ => (BallR.grid_ok _).mul
        (BallR.grid_ok _))).le (pointCap_ok _) he

end Hints

open Hints
variable {B : Bulk ℝ}

def pointRate (fast : Bool) : ℝ := if fast then 0.54 else 0.34

theorem point_cost (hb : B.correct) (fast : Bool) (j : Mode) :
    Column (tailRows.atFreq B.b (pointRate fast) (gridFreq j))
      (BallR.grid (pointMax fast j)) := by
  obtain ⟨he,hu⟩ := point_price fast j.2
  have hk : 0 < pointRate fast := by cases fast <;> norm_num [pointRate]
  have hv : 0 ≤ 4/3-2*pointRate fast*0.34 := by cases fast <;> norm_num [pointRate]
  have ha : (if fast then τB else σB).Holds (pointRate fast) := by
    cases fast
    · exact sigma_ok
    exact tau_ok
  exact (price_tail hb hk hv ha (freq_ok j) (freq_ok j) ⟨le_rfl,le_rfl⟩ he).mono hu

theorem point_budget (hb : B.correct) {c : ℕ} (hc : c < 23) {f : ℤ → ℂ}
    (hf : ∀ j ∈ modes, (mode c j).Holds (f j)) :
    Budget (fun i => restrictRow i fun n d => pointAct n 0.34 d B.b
      (pointRate (c != 22)) f) (pointCap (c != 22)) := by
  let b := c != 22
  let g := fun (j : Mode) (i : Tail) => f j * tailRows.atFreq B.b (pointRate b) (gridFreq j) i
  have hh (j : Mode) : Column (g j)
      (BallR.grid (waveNorm c j) * BallR.grid (pointMax b j)) :=
    ((point_cost hb b j).scale (f j)).mono
      (mul_le_mul_of_nonneg_right (BallR.norm_upper (hf _ j.2)) (BallR.grid_nonneg _))
  have he : (fun i => restrictRow i fun n d => pointAct n 0.34 d B.b (pointRate b) f) =
      (fun i => (∑ j : Mode, g j i).re) := by
    funext i
    by_cases hi : Active i.1 <;>
      simp [g,restrictRow,pointAct,Rows.atFreq,Rows.read,tailRows,hi]
  rw [he]
  exact ((Column.total hh).mono (points_limit hc)).re

theorem exchange_bound (hb : B.correct) : ColBound (matrix B).C fastCap := by
  intro i
  have h := (label i).1
  have hh := point_budget hb (show idx i < 23 by omega) (fun _ hj => wave_slot i hj)
  rw [show (idx i != 22) = true from bne_iff_ne.mpr h.ne] at hh
  exact hh

theorem exchange_fixed (hb : B.correct) :
    Budget (fun i => restrictRow i fun n d => fastCol n 0.34 d B.b 0 false) fastCap :=
  point_budget hb (by decide : 0 < 23) (fun _ hj => wave_zero hj)

theorem exchange_slow (hb : B.correct) :
    Budget (fun i => restrictRow i fun n d => slowCol n 0.34 d B.b) (1.27/10^7) :=
  point_budget hb (by decide : 22 < 23) (fun _ hj => wave_principal hj)

end Interpolation

end PlanarLJ.Spectral
