import SignRigidity
import CapLayers
import CapBonus
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {B : Bulk ℝ} {F : ℕ → ℝ} {n : ℕ} {X : Config ℝ}

private theorem repeated_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 2 ≤ n) (k : ℕ) (hk : 0 < k) :
    F (k*n) ≤ (k:ℝ)*(F n-(2+127/4608)) + (2+127/4608) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ]
    by_cases h : k = 0
    · subst k
      simp
    have hp : 0 < k*n := Nat.mul_pos (by omega) (by omega)
    have hz : 2 ≤ k*n := hn.trans (Nat.le_mul_of_pos_left n (by omega))
    have hj := star_binding hb hm hp (by omega : 0 < n) (by omega)
    linarith only [hj,ih (by omega)]

private theorem minimum_floor (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 2 ≤ n) : (n:ℝ)*eStar B + (2+127/4608) ≤ F n := by
  by_contra! h
  let d := (n:ℝ)*eStar B + (2+127/4608) - F n
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt ((2+127/4608)/d)
  have hp : 0 < k := Nat.cast_pos.mp ((by positivity : 0 < (2+127/4608)/d).trans hk)
  have hs := (finiteSharpIff hm).mp (sharp_bulk hb) (k*n)
  rw [natR_real,Nat.cast_mul] at hs
  have hv := (div_lt_iff₀ hd).mp hk
  unfold d at hv
  linarith only [hv,hs,repeated_binding hb hm hn k hp]

/-- A uniform strict gap above the bulk line for every nonempty finite
configuration. There is no separation hypothesis. -/
theorem finite_gap (hb : B.correct) (hx : X.Nodup) (hn : 0 < X.length) :
    2+127/4608 < delta B X := by
  obtain ⟨F,hm⟩ := minimumSequence realField hb
  have hu := (hm X.length).2 X ⟨hx,rfl⟩
  rw [delta,natR_real]
  by_cases h : X.length = 1
  · rw [h,minimumOne (hm 1)] at hu
    rw [h,Nat.cast_one]
    linarith only [hu,energyCeiling hb]
  have ht := minimum_floor hb hm (show 2 ≤ X.length + X.length by omega)
  rw [Nat.cast_add] at ht
  linarith only [ht,hu,star_binding_strict hb hm hn hn (by omega)]

theorem exact_margin (hb : B.correct) : Margin (comparisonKernel hb) :=
  fun hl hu => overlap_margin hb hl hu

theorem graph_energy (hb : B.correct) (hn : X.Nodup) (hs : Loose X)
    {E : Pt → Pt → Prop} (hE : Extends X E) :
    total2 X (comparisonKernel hb).kernel / 2 + vsum X (graphPay X E) ≤ delta B X :=
  graph_bound hb (exact_margin hb) hn hs hE

theorem local_graph (hb : B.correct) (Y : Layer) (hs : Loose Y.X)
    {E : Pt → Pt → Prop} (hE : Extends Y.X E) (χ : Cut) :
    Y.ε * PlanarLJ.Cap.act Y χ (graphPay Y.X E) ≤
      Y.rest (comparisonKernel hb) χ + 3/16*χ.L*Y.ε^2*delta B Y.X :=
  graph_floor hb (exact_margin hb) hs hE χ

/-- Equivalence for the original profile premise. All particle
distribution and Hausdorff conclusions follow once these two claims
are established. -/
theorem remaining_iff (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    {S : Surface ℝ} (hs : S.correct B Real.sqrt) :
    ProfilesAvailable B Real.sqrt S F ↔
    expansion B Real.sqrt S F ∧
      ∀ X, GroundSequence B F X → ∀ f, Increasing f →
        ∃ g p u, Increasing g ∧ unit u ∧ Aligned B S X (fun j => f (g j)) p u :=
  profiles_iff_alignment hb ((comparisonKernel hb).comparison hb) hs hm

/-- An alternative forward proof requiring only the field construction
for confined separated layers, with the actual kernel fixed. -/
theorem selection_via_layers
    (h : ∀ (B : Bulk ℝ) (hb : B.correct) (S : Surface ℝ), S.correct B Real.sqrt →
      LayerEstimate (comparisonKernel hb) S) : RealTarget := by
  apply PlanarLJ.Cap.selection
  · exact fun _ hb => comparison hb
  · exact fun _ hb _ _ hm _ hs => PlanarLJ.Recovery.recovery_upper hb hs hm
  · exact fun _ hb _ _ hm _ hs => ⟨(h _ hb _ hs).limits hb hs hm⟩

end Interpolation

end PlanarLJ.Spectral
