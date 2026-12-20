import CapSelection
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ} {c : Pt → ℝ}

/-- One physical cell, with the exterior lattice sum in its cost. -/
structure Patch (B : Bulk ℝ) (ν : Pt) where
  l : ℝ
  X : Config ℝ
  q : ℝ
  pos : 0 < l
  valid : admissibleCell B Real.sqrt ν l X
  value : limit (cellPartial B ν l X) q

/-- Select the size independently on each side. No simultaneous liminf
or optimizer for a cell is needed. -/
theorem choose_patch {ν : Pt} {u δ L : ℝ} (hu : tension B Real.sqrt ν u)
    (hd : 0 < δ) :
    ∃ p : Patch B ν, L ≤ p.l ∧ p.q ≤ p.l * (u+δ) := by
  obtain ⟨f,⟨l₀,h₀,hf⟩,_,hlim⟩ := hu
  obtain ⟨l,hl,h⟩ := hlim (δ/2) (by positivity) (max l₀ L)
  have hl' := (le_max_left _ _).trans hl
  have hp := h₀.trans_le hl'
  obtain ⟨q,⟨X,hx,hq⟩,hnear⟩ := (hf l hl').2.2 (l*(δ/2)) (by positivity)
  exact ⟨⟨l,X,q,hp,hx,hq⟩,(le_max_right _ _).trans hl,
    by change q ≤ l * (u+δ); linarith only [hnear,(div_lt_iff₀ hp).mp h]⟩

/-- Remaining finite construction for a fixed outer polygon. The common
lower size r² is chosen first. D can depend on the entire family of cells.
The number of copies has only an upper constraint. Each copy
may be charged a seam error C√l in addition to its actual cost. -/
def Mosaic (B : Bulk ℝ) (c : Pt → ℝ) : Prop :=
  ∀ g, FiniteOuter c g → 0 < area g →
    ∃ (n : ℕ) (e : Fin n → Side) (C : ℝ), (∀ i, Active c (e i)) ∧
      (∑ i, cross (e i).a (e i).b) = 2*area g ∧ 1 ≤ C ∧
      ∀ r : ℝ, C ≤ r → ∀ p : (i : Fin n) → Patch B (e i).ν, (∀ i, r^2 ≤ (p i).l) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, D ≤ t → 0 < t →
      ∃ (Y : Config ℝ) (k : Fin n → ℕ), Y.Nodup ∧
        |B.b*(Y.length : ℝ) - area g*t^2| ≤ D*t ∧
        (∀ i, (k i : ℝ)*(p i).l ≤ t*(e i).len) ∧
        delta B Y ≤ (∑ i, (k i : ℝ)*((p i).q + C*√((p i).l))) + C*t/r + D

theorem mosaic_tests (hb : B.correct) (K : Comparison B Real.sqrt)
    (hc : CellLaw B Real.sqrt c) (H : Mosaic B c) : PolygonTests18 B c := by
  intro g V hg hv hV d hd
  have eq : V = area g := tendsto_nhds_unique (limit_iff.mp hv) (limit_iff.mp (grid_area g))
  subst V
  obtain ⟨n,e,C,ha,hs,hC,hbuild⟩ := H g hg hV
  let P := ∑ i, (e i).len
  have hP : 0 ≤ P := Finset.sum_nonneg (fun i _ => (ha i).2.1.le)
  let δ := (d/3)/(P+1)
  have hd' : 0 < δ := by unfold δ; positivity
  have hsmall : P*δ ≤ d/3 := by
    have he : δ*(P+1) = d/3 := div_mul_cancel₀ _ (by positivity)
    linarith only [hd',he]
  let r := max (max C (3*C/d)) (2*C/δ)
  have hr : C ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr' : 0 < r := by linarith
  have herr : 3*C ≤ r*d := (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_left _ _))
  choose p hl hq using fun i : Fin n =>
    choose_patch (L := r^2) (hc _ (ha i).1) (half_pos hd')
  obtain ⟨D,hD,Ht⟩ := hbuild r hr p hl
  refine ⟨max 1 (max D (3*D/d)),?_⟩
  intro t ht ht'
  obtain ⟨ht1,htD,htd⟩ := (le_of_max_le_left ht |> fun H =>
    And.intro H (max_le_iff.mp (le_of_max_le_right ht)))
  have hdt := (div_le_iff₀ hd).mp htd
  obtain ⟨Y,k,hy,hcount,hnum,he⟩ := Ht t htD ht'
  have hbnd (i) : (k i : ℝ)*((p i).q+C*√((p i).l)) ≤
      t*(cross (e i).a (e i).b+(e i).len*δ) := by
    have hl' := (Real.le_sqrt hr'.le (p i).pos.le).mpr (hl i)
    have hc' : 2*C ≤ √((p i).l)*δ :=
      (div_le_iff₀ hd').mp ((le_max_right _ _).trans hl')
    have hcost : (p i).q+C*√((p i).l) ≤ (p i).l*(c (e i).ν+δ) := by
      have hseam := mul_le_mul_of_nonneg_left hc' (Real.sqrt_nonneg (p i).l)
      rw [← mul_assoc _ _ δ,← pow_two,Real.sq_sqrt (p i).pos.le] at hseam
      linarith only [hq i,hseam]
    have hpos := cell_tension_floor K hb (ha i).1 (hc _ (ha i).1)
    have hu := mul_le_mul_of_nonneg_right (hnum i)
      (show 0 ≤ c (e i).ν + δ by linarith only [hd',hpos])
    rw [← edge_cost (ha i)]
    linarith only [hu,mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) (k i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbnd i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hs,← Finset.sum_mul] at hsum
  have hstrip : C*t/r ≤ t*(d/3) := by
    apply (div_le_iff₀ hr').mpr
    linarith only [mul_le_mul_of_nonneg_right herr ht'.le]
  have hcount' : D*t ≤ d*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right hdt ht'.le, mul_nonneg hD ht'.le]
  rw [delta,natR_real] at he
  refine ⟨Y.length,Y,⟨hy,rfl⟩,?_⟩
  rw [natR_real]
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hcount
  refine ⟨by linarith only [hc₁,hcount'],by linarith only [hc₂,hcount'],?_⟩
  unfold P at hsmall
  linarith only [he,hsum,hstrip,hdt,mul_le_mul_of_nonneg_left hsmall ht'.le]

theorem upper_of_mosaic (hb : B.correct) (K : Comparison B Real.sqrt)
    (hs : S.correct B Real.sqrt) (hm : ∀ n, minimum B n (F n))
    (H : Mosaic B S.c) : Upper B S F :=
  upper_of_polygons hb hs hm (mosaic_tests hb K hs.1 H)

end PlanarLJ.Cap
