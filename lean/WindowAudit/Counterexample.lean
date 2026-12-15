import WindowAudit.Bridges
import WindowAudit.Energy

/-! Quantifiers for the disputed implication. Surface scale here is m, since N = 2m².
    A strict empty circle is a sufficient edge predicate. Enlarging the set of
    edges can only enlarge the union. No properties of triangulation algorithms
    are needed by the area estimate. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace WindowAudit

def admissible (Y : ℕ → Finset P) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
    (Y m).card = 2*m^2 ∧
    (∀ x ∈ Y m, ∀ y ∈ Y m, x ≠ y → 1 ≤ d2 x y) ∧
    (∀ p ∈ Y m, |p.1| ≤ 3*(m:ℝ) ∧ |p.2| ≤ 3*(m:ℝ)) ∧
    |excess alphaStar (Y m)| ≤ C * m

theorem grid_admissible : admissible X :=
  ⟨cost alphaStar + crossC alphaStar,add_nonneg (cost_nonneg _) (crossC_nonneg _),
    fun _ hm => ⟨X_card hm,X_separated hm,X_box,excess_bound alphaStar hm⟩⟩

theorem strict_bridges {m : ℕ} (hm : 1 ≤ m) :
    (bridges m).card = m ∧
      ∀ e ∈ bridges m, strictEdge (X m) e ∧ ¬nearUnit e ∧ d2 e.1 e.2 = 3*(m:ℝ)^2 := by
  refine ⟨bridges_card m,?_⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact ⟨bridge_strict hm hi,fun h => (bridge_long hm i).not_ge h.2,bridge_d2 _ _⟩

theorem refute_all_edges {δ H : ℝ} (hsmall : δ < 2/100) (hH : 1 ≤ H) :
    ¬ ∀ Y : ℕ → Finset P, admissible Y →
      Tendsto (fun m => volume (edgeTubes (Y m) δ H) / (Y m).card) atTop (𝓝 0) := by
  intro h
  exact old_area_not_vanishing hsmall.le hH
    (h X grid_admissible)

/-- Applies to *any* selection of regions that contains all the strict-edge tubes. -/
theorem no_vanishing_superset {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H)
    (regions : ℕ → Set P) (hs : ∀ m : ℕ, 1 ≤ m → edgeTubes (X m) δ H ⊆ regions m) :
    ¬ Tendsto (fun m => volume (regions m) / (X m).card) atTop (𝓝 0) := by
  intro h
  have hb : (0:ℝ≥0∞) < ENNReal.ofReal b := ENNReal.ofReal_pos.mpr bpos
  exact hb.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds h
    (eventually_atTop.2 ⟨1,fun m hm => (macroscopic_lower hm hδ hH).trans
      (ENNReal.div_le_div_right (measure_mono (hs m hm)) _)⟩))

end WindowAudit
