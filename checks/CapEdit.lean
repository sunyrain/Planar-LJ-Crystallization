import CapPrepare
import CapEditLocal
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {S : Surface ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer} {u : Pt}
  {K : Pt → Prop} {V W : Config ℝ} {n : ℕ}

/-- A move is one deletion and one insertion, both measured with
the same original particle count and macroscopic translation. -/
private theorem edit_test (he : LocalEdit V W) (N : ℕ) (D : Config ℝ → ℝ)
    (hd : ∀ {x V W}, (∀ z, z ≠ x → (z ∈ V ↔ z ∈ W)) → D V ≤ D W + 32/(N:ℝ)) :
    D V ≤ D W + 64/(N:ℝ) := by
  obtain ⟨x,A,hp,he⟩ := he
  have hx : ∀ z, z ≠ x → (z ∈ V ↔ z ∈ A) := by
    intro z hz
    rw [hp.mem_iff,List.mem_cons,or_iff_right hz]
  have h := hd hx
  rcases he with rfl|⟨y,rfl,_⟩
  · exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  have hy : ∀ z, z ≠ y → (z ∈ A ↔ z ∈ y::A) := by
    intro z hz
    rw [List.mem_cons,or_iff_right hz]
  have h' := hd hy
  exact (h.trans (add_le_add h' le_rfl)).trans_eq (by ring)

theorem edits_test (he : Edits B V W n) (N : ℕ) (D : Config ℝ → ℝ)
    (hd : ∀ {x V W}, (∀ z, z ≠ x → (z ∈ V ↔ z ∈ W)) → D V ≤ D W + 32/(N:ℝ)) :
    D V ≤ D W + 64*(n:ℝ)/(N:ℝ) := by
  induction he with
  | done => simp
  | next step _ ih =>
    have h := edit_test step.1 N D hd
    exact (h.trans (add_le_add ih le_rfl)).trans_eq (by rw [Nat.cast_succ]; ring)

/-- The bound is uniform in the target crystal. It does not require
separation, unique triangles or a degree bound at any intermediate step. -/
theorem edits_error (hK : IsCompact {x | K x}) (hv : Convex ℝ {x | K x})
    (hu : unit u) (he : Edits B V W n) (N : ℕ) (p : Pt) :
    L1Error N p V K u ≤ L1Error N p W K u + 64*(n:ℝ)/(N:ℝ) := by
  exact edits_test he N (fun Z => L1Error N p Z K u) (fun hs => single_site_error hK hv hu hs N p)

theorem Prepared.transfer (hp : Prepared B X h Y) (hb : B.correct)
    (hm : ∀ n, minimum B n (F n)) (hx : GroundSequence B F X) (hi : Increasing h)
    (D : ℕ → Config ℝ → ℝ) (h₀ : ∀ j, 0 ≤ D j (X (h j)))
    (hed : ∀ j V W n, Edits B V W n → D j V ≤ D j W + 64*(n:ℝ)/(h j:ℝ))
    (ha : Tendsto (fun j => D j (Y j).X) atTop (𝓝 0)) :
    Tendsto (fun j => D j (X (h j))) atTop (𝓝 0) := by
  have hh : Tendsto h atTop atTop := tendsto_atTop_mono (grows hi) tendsto_id
  have ht : Tendsto (fun j => 64*editsLimit B/(h j:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,mul_one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat.comp hh).const_mul (64*editsLimit B)
  have hz := ha.add ht
  rw [zero_add] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall h₀)
  filter_upwards [hp] with j hj
  obtain ⟨_,n,he⟩ := hj
  have hb' := editBudget realField hb hm (hx _).1 (hx _).2 (Y j).sep.1 he
  rw [natR_real] at hb'
  apply (hed j _ _ _ he).trans
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb' (by norm_num)) (by positivity))

/-- Alignment may be proved entirely on the edited layer. A ground
sequence has a uniform edit budget, hence the extra cost vanishes. -/
theorem transfer_alignment (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : GroundSequence B F X) (hi : Increasing h) (hp : Prepared B X h Y)
    (hu : unit u) (ha : Tendsto (fun j =>
      L1Error (h j) (Y j).p (Y j).X (crystal B Real.sqrt S.c S.A u) u) atTop (𝓝 0)) :
    Aligned B S X h (fun j => (Y j).p) u := by
  obtain ⟨hc,hv⟩ := crystal_body B S u
  exact hp.transfer hb hm hx hi
    (fun j V => L1Error (h j) (Y j).p V (crystal B Real.sqrt S.c S.A u) u)
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j _ _ _ he => edits_error hc hv hu he (h j) (Y j).p) ha

end PlanarLJ.Cap
