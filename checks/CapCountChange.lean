import CapCountSep
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Push Classical

variable {B : Bulk ℝ} {X Z : Config ℝ} {n : ℕ}

/-- The endpoint configurations alone control the symmetric difference.
The two packing scales may be different. -/
theorem changes {s t : ℝ} {a b : ℕ} (hx : PlanarLJ.Analysis.Sep s X)
    (hz : PlanarLJ.Analysis.Sep t Z) (he : Edits B X Z n) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hv : 3*1.02 ≤ (a:ℝ)*s) (hw : 3*1.02 ≤ (b:ℝ)*t) :
    (bad X \ bad Z).card + (bad Z \ bad X).card ≤ n * (a*a + b*b) := by
  have h₀ := edits_lost he
  have h₁ : (Z.toFinset \ X.toFinset).card ≤ (X.toFinset \ Z.toFinset).card := by
    rw [Finset.card_sdiff_le_card_sdiff_iff,List.toFinset_card_of_nodup hx.1,
      List.toFinset_card_of_nodup hz.1]
    exact (editsBound he).1
  have hd : Disjoint (bad X \ bad Z) (bad Z \ bad X) := by
    exact Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1
  rw [← Finset.card_union_of_disjoint hd,Nat.mul_add]
  have hc : (bad X \ bad Z) ∪ (bad Z \ bad X) ⊆ Star.affected X Z ∪ Star.affected Z X :=
    Finset.union_subset Star.affected_subset ((Finset.union_comm (Star.affected Z X) (Star.affected X Z)) ▸
      (Star.affected_subset (X := Z) (Z := X)))
  exact ((Finset.card_le_card hc).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add
    ((Star.affected_card hx hs ha hv).trans (Nat.mul_le_mul_right _ h₀))
    ((Star.affected_card hz ht hb hw).trans (Nat.mul_le_mul_right _ (h₁.trans h₀))))

theorem Star.edited (hx : PlanarLJ.Analysis.Sep (1/2) X) (ht : Z.Nodup)
    (hs : Loose Z) (he : Edits B X Z n) : (bad X).card ≤ n*65 + (bad Z).card := by
  have hz : PlanarLJ.Analysis.Sep (855/1000) Z :=
    ⟨ht,fun a ha b hb hh => by linarith only [hs a ha b hb hh]⟩
  have hu := changes (a := 7) (b := 4) hx hz he (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have h := Finset.card_le_card_sdiff_add_card (s := bad X) (t := bad Z)
  omega

theorem changed_card (hw : Wide X) (hz : Wide Z) (hx : X.Nodup) (ht : Z.Nodup)
    (he : Edits B X Z n) :
    (bad X \ bad Z).card + (bad Z \ bad X).card ≤ n*32 := by
  have sep {V : Config ℝ} (hv : V.Nodup) (h : Wide V) : PlanarLJ.Analysis.Sep 0.82 V :=
    ⟨hv,fun a ha b hb hh => by linarith only [h a ha b hb hh]⟩
  exact changes (a := 4) (b := 4) (sep hx hw) (sep ht hz) he
    (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)

end Count

end PlanarLJ.Cap
