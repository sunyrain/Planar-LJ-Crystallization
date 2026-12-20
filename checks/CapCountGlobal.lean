import CapCountPaid
import CapCountChange
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical

variable {B : Bulk ℝ} {J : KernelData B} {X : Config ℝ}

def wideC : ℝ := 65*10^12

theorem wideC_pos : 0 < wideC := by norm_num [wideC]

/-- The edited star count and the cost of changing the stars use
disjoint portions of the original excess. -/
theorem sep_count (hb : B.correct) (hj : Margin J) (hx : PlanarLJ.Analysis.Sep (1/2) X) :
    ((bad X).card : ℝ) ≤ wideC * delta B X := by
  obtain ⟨Z,n,he,ht,hs⟩ := finiteImprovement realField hb packing_b X hx.1
  have hc := Star.edited hx ht hs he
  have hc' : ((bad X).card : ℝ) ≤ n * 65 + ((bad Z).card : ℝ) := by exact_mod_cast hc
  have hd := (editsBound he).2.2
  rw [natR_real] at hd
  have hz : ((bad Z).card : ℝ) ≤ wideC * delta B Z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (loose_count hb hj ht hs) wideC_pos.le)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num [wideC,PlanarLJ.LocalEnergy.gamma])
  unfold wideC at hz ⊢
  linarith only [hc',hd,hz]

theorem wide_sep (hn : X.Nodup) (hw : Wide X) : PlanarLJ.Analysis.Sep (1/2) X :=
  ⟨hn,fun a ha b hb he => by linarith only [hw a ha b hb he]⟩

theorem wide_count (hb : B.correct) (hj : Margin J) (hn : X.Nodup) (hw : Wide X) :
    ((bad X).card : ℝ) ≤ wideC * delta B X :=
  sep_count hb hj (wide_sep hn hw)

end PlanarLJ.Cap.Count
