import CapCharge
import CapCountFloor
import CapCountLimit
import CapFanFamily
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

open PlanarLJ.LocalEnergy Trace
variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {μ Λ : Measure Pt} {A : Set Pt}

theorem loose_count {X : Config ℝ} (hb : B.correct) (hm : Margin J)
    (hn : X.Nodup) (hs : Loose X) :
    gamma * ((bad X).card : ℝ) ≤ delta B X := by
  by_cases hx : 1 < X.length
  · obtain ⟨M,ha,hp⟩ := Triangulation.mesh_exists hn hx
    exact (card_upper ha hp hn hs).trans (Drawing.total_le (ha.drawing hn hs) hb hm hn hs)
  have hc : ((bad X).card : ℝ) ≤ (X.length:ℝ) := by
    exact_mod_cast (Finset.card_filter_le X.toFinset _).trans X.toFinset_card_le
  have he : energy B X = 0 := by
    match X with
    | [] => simp [energy,vsum]
    | [x] => simp [energy,vsum,pair]
    | _::_::_ => simp at hx
  rw [delta,he,natR_real,zero_sub,← mul_neg,mul_comm gamma]
  apply mul_le_mul hc _ gamma_pos.le (Nat.cast_nonneg _)
  have h₁ : gamma ≤ 1 := by norm_num [gamma]
  linarith only [energyCeiling hb,h₁]

theorem paid (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) : Paid J Y := by
  obtain ⟨M,hM⟩ := hy.family
  have hr := hM.well.ready hy
  intro χ δ hd
  have hh : 0 < δ/2 := by positivity
  have hv := (hr.excess_vanish hy hb hm).const_mul (42/10 * (2*χ.L))
  rw [mul_zero] at hv
  filter_upwards [hM.well,hM.pointed,hy.control,hr.assigned hy hb hm χ _ hh,
    hv.eventually_lt_const hh] with j hj hp hc ha ht
  have hd' := hj.drawing (Y j).sep.1 hc.2.1
  have hn : 0 ≤ 2*χ.L := mul_nonneg (by norm_num) χ.nonneg
  have hu := finite_upper (Z := Y j) (f := fun p => χ.f p^2) hj hp hc.2.1
    (fun _ => sq_nonneg _) hn (test_lip χ)
  rw [Drawing.mass_eq hd'] at ha
  simp only [Push.test] at ha
  simp_rw [mul_comm (χ.f _ ^ 2)] at ha
  have he := mul_le_mul_of_nonneg_left (Drawing.total_le hd' hb hm (Y j).sep.1 hc.2.1)
    (show 0 ≤ 42/10*(2*χ.L)*(Y j).ε^2 by positivity)
  linarith only [hu,ha,he,ht]

theorem compact_count (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) :
    ∃ (u : ℕ → ℕ) (Λ : Measure Pt), StrictMono u ∧ IsFiniteMeasure Λ ∧ Limit (Y ∘ u) Λ := by
  apply compact (isCompact_closedBall origin (capC B+editsLimit B))
    (div_pos (show 0 < |e|+1 by positivity) gamma_pos)
  filter_upwards [hy.control,hy.energy 1 zero_lt_one] with j hj he
  refine ⟨(le_div_iff₀ gamma_pos).mpr ?_,hj.2.2.2.2⟩
  have ht := mul_le_mul_of_nonneg_left (loose_count hb hm (Y j).sep.1 hj.2.1) (Y j).pos.le
  simp only [count,Finset.sum_const,nsmul_eq_mul,mul_one]
  linarith only [he,ht,le_abs_self e]

end Count

end PlanarLJ.Cap
