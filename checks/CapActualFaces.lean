import CapControl
import CapFaceBuild
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ}
  {h : ℕ → ℕ} {p : ℕ → Pt} {S : Surface ℝ} {u : Pt}

theorem mesh_limit (hi : Increasing h) :
    Tendsto (fun j => 1/√(h j:ℝ)) atTop (𝓝 0) := by
  have hh : Tendsto h atTop atTop := tendsto_atTop_mono (grows hi) tendsto_id
  simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_div zero_le_one,Real.sqrt_one]
    using (tendsto_one_div_atTop_nhds_zero_nat.comp hh).sqrt

theorem faces_vanish (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ k, minimum B k (F k)) (hx : GroundSequence B F X)
    (hi : Increasing h) (p : ℕ → Pt) :
    Tendsto (fun j => (goodFaces
      (ground_wide hb hm (hx (h j)).1 (hx (h j)).2) (h j) (p j)).loss B) atTop (𝓝 0) := by
  have hh : Tendsto h atTop atTop := tendsto_atTop_mono (grows hi) tendsto_id
  have ht := (((mesh_limit hi).const_mul (3/8 * upperC B)).add
    ((tendsto_one_div_atTop_nhds_zero_nat.comp hh).const_mul (18 * editsLimit B))).const_mul
      (27/4:ℝ)
  simp only [mul_zero,add_zero,Function.comp_def] at ht
  have hv := ht.sqrt
  rw [Real.sqrt_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with j hj
  obtain ⟨hxj,hej⟩ := hx (h j)
  have hn : (0:ℝ) < h j := by exact_mod_cast hj
  have hs := ground_strain hb K hm hxj hej
  apply Real.le_sqrt_of_sq_le
  apply (loss_square_small hb (ground_wide hb hm hxj hej) (h j) (p j) hxj.2).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_div_of_nonneg_right hs hn.le).trans_eq
  rw [add_div,mul_div_assoc,show √(h j:ℝ) / (h j:ℝ) = 1/√(h j:ℝ) by
    rw [div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne',Real.mul_self_sqrt hn.le,one_mul]]
  ring

/-- The cover is available before a subsequence or translation has been
chosen. Only the initial configuration supplies faces. -/
def ground_faces (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ k, minimum B k (F k)) (hx : GroundSequence B F X)
    (hi : Increasing h) (p : ℕ → Pt) : FaceCover B X h p where
  faces j := goodFaces (ground_wide hb hm (hx (h j)).1 (hx (h j)).2) (h j) (p j)
  mesh := by
    have ht := (mesh_limit hi).const_mul 2
    rw [mul_zero] at ht
    exact ht.congr fun j => by change 2*(1/√(h j:ℝ)) = 2/√(h j:ℝ); ring
  loss := faces_vanish hb K hm hx hi p

theorem joint_of_alignment (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ k, minimum B k (F k)) (hs : S.correct B Real.sqrt)
    (hx : GroundSequence B F X) (hi : Increasing h) (hu : unit u) (ha : Aligned B S X h p u) :
    jointAlong B Real.sqrt S X h p u :=
  joint_of_tiles hb hs hu (fun n => (hx n).1) hi
    ((ground_faces hb K hm hx hi p).toCover hb) ha

end PlanarLJ.Cap
