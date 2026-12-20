import CapEnergyEditRows
import CapGap
import CapCountCenter
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Classical

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ} {h : ℕ → ℕ}
  {Y : ℕ → Layer} {e C : ℝ} {f : Pt → ℝ}

/-- Tested site excesses on the original sample. The edited layer
keeps the same particle normalization and the same translation. -/
def rawEnergy (B : Bulk ℝ) (N : ℕ) (p : Pt) (X : Config ℝ) (f : Pt → ℝ) :=
  (1/√(N:ℝ)) * vsum X fun x => f (relocate Real.sqrt N p x) * rowDelta B X x

theorem raw_energy_error {V : Config ℝ} {Z : Layer} {N n : ℕ}
    (hb : B.correct) (hs : PlanarLJ.Analysis.Sep (1/2) V)
    (he : Edits B V Z.X n) (hε : Z.ε = 1/√(N:ℝ))
    (hc : 0 ≤ C) (hw : ∀ x, x ∈ V ∨ x ∈ Z.X → ‖f (Z.point x)‖ ≤ C) :
    |rawEnergy B N Z.p V f - Z.testEnergy B f| ≤ Z.ε * ((n:ℝ)*(1620000*C)) := by
  have hp (x : Pt) : relocate Real.sqrt N Z.p x = Z.point x := by
    rw [relocate,natR_real,Layer.point,hε]
  unfold rawEnergy Layer.testEnergy
  simp_rw [hp,← hε]
  rw [← mul_sub,abs_mul,abs_of_pos Z.pos]
  apply mul_le_mul_of_nonneg_left _ Z.pos.le
  exact energy_edits (w := fun x => f (Z.point x)) hb hs Z.sep he hc
    (fun x hx => by simpa only [Real.norm_eq_abs] using hw x hx)

/-- Uniformity over all tests bounded on the two supports. The test
may even vary with the sample. -/
theorem raw_sub_energy_uniform (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hy : Confined B h Y e) (hp : Prepared B X h Y)
    {w : ℕ → Pt → ℝ} (hc : 0 ≤ C) (hw : ∀ᶠ j in atTop,
      ∀ x, x ∈ X (h j) ∨ x ∈ (Y j).X → ‖w j ((Y j).point x)‖ ≤ C) :
    Tendsto (fun j => rawEnergy B (h j) (Y j).p (X (h j)) (w j) -
      (Y j).testEnergy B (w j)) atTop (𝓝 0) := by
  have hz := hy.mesh.mul_const (editsLimit B * (1620000*C))
  rw [zero_mul] at hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [hp,hw] with j hj hj'
  obtain ⟨hε,n,he⟩ := hj
  obtain ⟨hv,heq⟩ := hx (h j)
  have hs : PlanarLJ.Analysis.Sep (1/2) (X (h j)) :=
    ⟨hv.1,fun x hx y hy hne => by
      linarith only [ground_wide hb hm hv heq x hx y hy hne]⟩
  have hu := editBudget realField hb hm hv heq (Y j).sep.1 he
  rw [natR_real] at hu
  rw [Real.norm_eq_abs]
  apply (raw_energy_error hb hs he hε hc hj').trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) (Y j).pos.le

theorem raw_sub_energy_bounded (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hy : Confined B h Y e) (hp : Prepared B X h Y)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun j => rawEnergy B (h j) (Y j).p (X (h j)) f -
      (Y j).testEnergy B f) atTop (𝓝 0) :=
  raw_sub_energy_uniform (w := fun _ => f) hb hm hx hy hp ((norm_nonneg _).trans (hf origin))
    (Eventually.of_forall fun _ _ _ => hf _)

theorem raw_sub_energy (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hy : Confined B h Y e) (hp : Prepared B X h Y)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun j => rawEnergy B (h j) (Y j).p (X (h j)) f -
      (Y j).testEnergy B f) atTop (𝓝 0) := by
  obtain ⟨_,hc⟩ := hk.exists_bound_of_continuous hf
  exact raw_sub_energy_bounded hb hm hx hy hp hc

/-- Eventually the two atomic supports share a point. The original
ground-state diameter bound then works in the very same frame. -/
theorem energy_support (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : GroundSequence B F X)
    (hy : Confined B h Y e) (hp : Prepared B X h Y) :
    ∀ᶠ j in atTop, ∀ x, x ∈ X (h j) ∨ x ∈ (Y j).X →
      (Y j).point x ∈ Metric.closedBall origin (2*capC B + editsLimit B) := by
  have ht : Tendsto (fun j => (h j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (grows hy.grows) tendsto_id)
  filter_upwards [hp,hy.control,ht.eventually (eventually_gt_atTop (editsLimit B))]
    with j hj hc hn
  obtain ⟨hε,n,he⟩ := hj
  obtain ⟨hv,heq⟩ := hx (h j)
  have hu := editBudget realField hb hm hv heq (Y j).sep.1 he
  rw [natR_real] at hu
  have ha : ∃ a ∈ X (h j), a ∈ (Y j).X := by
    by_contra! hno
    have hd : (X (h j)).toFinset ⊆ (X (h j)).toFinset \ (Y j).X.toFinset := by
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨ha,fun hh =>
        hno a (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hh)⟩
    have hh := (Finset.card_le_card hd).trans (edits_lost he)
    rw [List.toFinset_card_of_nodup hv.1,hv.2] at hh
    exact hn.not_ge ((Nat.cast_le.mpr hh).trans hu)
  obtain ⟨a,ha,hz⟩ := ha
  have hpos : 0 < (h j:ℝ) := lt_of_le_of_lt (by unfold editsLimit; positivity) hn
  have hscale : (Y j).ε * √(h j:ℝ) = 1 := by
    rw [hε,div_mul_cancel₀ _ (by positivity)]
  intro x hmem
  rw [Metric.mem_closedBall]
  rcases hmem with hw|hw
  · apply (dist_triangle _ ((Y j).point a) _).trans
    rw [point_distance]
    have hd := mul_le_mul_of_nonneg_left (ground_span hb K hm hv heq ha hw) (Y j).pos.le
    linarith only [hd,congrArg (fun t => capC B*t) hscale,hc.2.2.2.2 a hz]
  linarith only [hc.2.2.2.2 x hw,capC_pos hb]

/-- Spatial continuity alone is sufficient. In particular, a Lipschitz
test needs neither bounded support nor a prescribed bound at infinity. -/
theorem raw_sub_energy_continuous (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : GroundSequence B F X)
    (hy : Confined B h Y e) (hp : Prepared B X h Y) (hf : Continuous f) :
    Tendsto (fun j => rawEnergy B (h j) (Y j).p (X (h j)) f -
      (Y j).testEnergy B f) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall origin (2*capC B + editsLimit B)).exists_bound_of_continuousOn
    hf.continuousOn
  apply raw_sub_energy_uniform (w := fun _ => f) hb hm hx hy hp (abs_nonneg C)
  filter_upwards [energy_support hb K hm hx hy hp] with j hj x hx
  exact (hC _ (hj x hx)).trans (le_abs_self C)

end PlanarLJ.Cap.Count
