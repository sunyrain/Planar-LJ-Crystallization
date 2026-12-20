import RecRecovery
import CapThreshold
import CapAverage
import CapFaces
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ}
  {h : ℕ → ℕ} {J : KernelData B} {e P T : ℝ} {Y : ℕ → Layer}

/-- An edited layer has the original normalization. Ignore finitely many
indices, in particular a possible initial configuration of size zero. -/
def Prepared (B : Bulk ℝ) (X : ℕ → Config ℝ) (h : ℕ → ℕ) (Y : ℕ → Layer) : Prop :=
  ∀ᶠ j in atTop, (Y j).ε = 1/√(h j : ℝ) ∧ ∃ n, Edits B (X (h j)) (Y j).X n

theorem prepared_bounds (hx : GroundSequence B F X) (hi : Increasing h)
    (he : limit (fun j => excess B Real.sqrt F (h j)) e) (H : Prepared B X h Y) :
    Tendsto (fun j => (Y j).ε) atTop (𝓝 0) ∧
    Tendsto (fun j => (Y j).ε^3 * ((Y j).X.length:ℝ)) atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (Y j).ε * delta B (Y j).X ≤ e + δ := by
  have hh : Tendsto h atTop atTop := tendsto_atTop_mono (grows hi) tendsto_id
  have hv : Tendsto (fun j => (Y j).ε) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_atTop_nhds_zero_nat.comp hh).sqrt
    rw [Real.sqrt_zero] at ht
    apply ht.congr'
    filter_upwards [H] with j hj
    simp only [Function.comp_apply,hj.1,Real.sqrt_div zero_le_one,Real.sqrt_one]
  refine ⟨hv,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    · filter_upwards with j
      exact mul_nonneg (pow_nonneg (Y j).pos.le _) (by positivity)
    filter_upwards [H,hh.eventually (eventually_ge_atTop 1)] with j hj hn
    obtain ⟨heps,n,hn'⟩ := hj
    have hl := (editsBound hn').1
    rw [(hx _).1.2] at hl
    have hp : (0:ℝ) < h j := by exact_mod_cast hn
    have hsq : (Y j).ε^2 * (h j : ℝ) = 1 := by
      rw [heps,div_pow,one_pow,Real.sq_sqrt hp.le,one_div,inv_mul_cancel₀ hp.ne']
    calc
      _ ≤ (Y j).ε^3 * (h j : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (pow_nonneg (Y j).pos.le _)
      _ = _ := by rw [pow_succ',mul_assoc,hsq,mul_one]
  intro δ hd
  filter_upwards [H,(limit_iff.mp he).eventually_lt_const (lt_add_of_pos_right e hd)]
    with j hj hE
  obtain ⟨heps,n,hn⟩ := hj
  have hl := (editsBound hn).2.2
  rw [natR_real] at hl
  have hle : delta B (Y j).X ≤ delta B (X (h j)) := by
    linarith only [hl,Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_left hle (Y j).pos.le).trans ?_
  rw [heps,delta,(hx _).2,(hx _).1.2,one_div,inv_mul_eq_div]
  simpa only [excess,natR_real] using hE.le

theorem trace_floor (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hx : GroundSequence B F X) (hi : Increasing h)
    (he : limit (fun j => excess B Real.sqrt F (h j)) e)
    (W : LocalData J S.c P T) (hp : Prepared B X h W.Y) :
    0 ≤ T ∧ P + 9/52*T ≤ e := by
  obtain ⟨hv,hsc,ht⟩ := prepared_bounds hx hi he hp
  exact local_floor hb hs.1 W hv hsc ht

/-- Remaining field inputs. Both label alignment and the face cover use
the translation of the edited layer. No particle convergence is an input. -/
structure Fields (J : KernelData B) (S : Surface ℝ) (F : ℕ → ℝ) where
  Z : Type
  P : Z → ℝ
  T : Z → ℝ
  single : Z → Prop
  geometry : ∀ z, leading B Real.sqrt S ≤ P z + circumRadius S.c * T z / 12
  equality : ∀ z, T z = 0 → P z = leading B Real.sqrt S → single z
  extract : ∀ X, GroundSequence B F X → ∀ f, Increasing f → ∀ e,
    limit (fun j => excess B Real.sqrt F (f j)) e → 0 ≤ e → e ≤ upperC B →
    e ≤ leading B Real.sqrt S →
    ∃ g z, Increasing g ∧ ∃ W : LocalData J S.c (P z) (T z),
      Prepared B X (fun j => f (g j)) W.Y ∧
      (single z → ∃ u, unit u ∧
        Nonempty (FaceCover B X (fun j => f (g j)) (fun j => (W.Y j).p)) ∧
        Aligned B S X (fun j => f (g j)) (fun j => (W.Y j).p) u)

def Fields.toLimits (hb : B.correct) (hs : S.correct B Real.sqrt)
    (H : Fields J S F) : Limits B S F where
  Z := H.Z
  P := H.P
  T := H.T
  single := H.single
  geometry := H.geometry
  equality := H.equality
  extract := by
    intro X hx f hf e he h0 h1 hup
    obtain ⟨g,z,hg,W,hp,hW⟩ := H.extract X hx f hf e he h0 h1 hup
    obtain ⟨ht,hlo⟩ := trace_floor hb hs hx (increaseComp hf hg) (along he hg) W hp
    refine ⟨g,z,hg,ht,by linarith only [ht,hlo],?_⟩
    intro hz
    obtain ⟨u,hu,⟨a⟩,hal⟩ := hW hz
    exact ⟨_,u,hu,joint_of_tiles hb hs hu (fun n => (hx n).1) (increaseComp hf hg) (a.toCover hb) hal⟩

/-- Only the analytic kernel and field constructions remain. Finite
polygon recovery is supplied by the independently proved upper bound. -/
theorem selection_from_cells
    (kernel : ∀ B : Bulk ℝ, B.correct → KernelData B)
    (fields : ∀ (B : Bulk ℝ) (hb : B.correct), sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      Nonempty (Fields (kernel B hb) S F)) : RealTarget := by
  apply selection
  · exact fun B hb => ⟨(kernel B hb).comparison hb⟩
  · intro B hb _ F hm S hs
    exact PlanarLJ.Recovery.recovery_upper hb hs hm
  · intro B hb hbulk F hm S hs
    obtain ⟨H⟩ := fields B hb hbulk F hm S hs
    exact ⟨H.toLimits hb hs⟩

end PlanarLJ.Cap

namespace PlanarLJ.RealCheck

/-- The original selection_three with just its polygon premise discharged.
The comparison and profile hypotheses are unchanged. -/
theorem selection_two
    (kernel : ∀ B : Bulk ℝ, B.correct → Nonempty (Comparison B Real.sqrt))
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget :=
  selection_three kernel (fun _ hb _ _ hs => PlanarLJ.Recovery.polygon_recovery hb hs) profiles

end PlanarLJ.RealCheck
