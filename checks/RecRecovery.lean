import RecEstimate
import RecCore
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

open Layout.Placement

/-- The positive area already in Surface.correct gives a uniform interior
bound by the sixfold orbit. No comparison kernel is needed in recovery. -/
theorem interior_of_area {S : Surface ℝ} (hb : B.correct) (hs : S.correct B Real.sqrt) :
    InteriorBound S.c := by
  have hn : ∃ x, wulff S.c x ∧ x ≠ origin := by
    by_contra! h
    have hm : {x | wulff S.c x} ⊆ {origin} := fun x hx => h x hx
    have hz : volume ({origin} : Set Pt) = 0 := by
      rw [show ({origin} : Set Pt) = ({(0:ℝ)} ×ˢ {(0:ℝ)}) by ext x; simp [origin,Prod.ext_iff]]
      change ((volume : Measure ℝ).prod volume) (_ ×ˢ _) = 0
      rw [Measure.prod_prod,measure_singleton,zero_mul]
    have he := measure_mono_null hm hz
    have hv := hs.2.1
    rw [area_is_volume hs,measureReal_def,he,ENNReal.toReal_zero] at hv
    exact lt_irrefl _ hv
  obtain ⟨x,hx,hne⟩ := hn
  have hp : 0 < norm2 x := by simpa [d2,csub,origin] using squarePos x _ hne
  have ht := mul_pos hb.1 (Real.sqrt_pos.mpr hp)
  exact ⟨_,half_pos ht,fun ν hu => by
    rw [two_mul,add_halves]
    exact sixfoldInradius realField hb hs.1 hx hu⟩

/-- For every fixed tolerance the same width H works at every sufficiently
large dilation. The sample is separated, with a pristine lattice core. -/
theorem polygon_sample (hb : B.correct) (P : Poly) (hc : CellLaw B Real.sqrt P.c)
    (hv : 0 < area P.g) {d : ℝ} (hd : 0 < d) :
    ∃ H : ℝ, 0 < H ∧ ∃ L : ℝ, ∀ T : ℝ, L ≤ T → 0 < T → ∃ Y : Finset Pt,
      PlanarLJ.Analysis.Sep (855/1000) Y.toList ∧
      (∀ x ∈ dilateP P (T-H), x ∈ Y ↔ Lattice B.b x) ∧
      (∀ x ∈ Y, x ∈ dilateP P (T+H)) ∧
      |B.b*Y.card-area P.g*T^2| ≤ d*T^2 ∧
      delta B Y.toList ≤ (2*area P.g+d)*T := by
  let ε := d/(6*area P.g)
  have he : 0 < ε := by unfold ε; positivity
  have hε : ε*(6*area P.g) = d := div_mul_cancel₀ _ (by positivity)
  obtain ⟨J,hJ⟩ := exists_nat_gt (3*(3072*shellCost P)/d)
  have hj : 3072*shellCost P/((J:ℝ)+1) ≤ d/3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(div_lt_iff₀ hd).mp hJ,hd]
  obtain ⟨D⟩ := layout_exists hc J he
  let C := 3*buffer P*area P.g + B.b*(2*area P.g/P.r)*(576*D.L^2)
  let H := 1536*cornersCost P (6*D.L)
  refine ⟨D.L/P.r,div_pos (by linarith [D.long]) P.hr,?_⟩
  refine ⟨max (max 2 (buffer P+1)) (max (6*D.L/P.r+1) (max (C/d) (3*H/d))),?_⟩
  intro T ht ht'
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄,ht₅⟩ := (show
    (2 ≤ T ∧ buffer P+1 ≤ T) ∧ 6*D.L/P.r+1 ≤ T ∧ C/d ≤ T ∧ 3*H/d ≤ T by
      simpa only [max_le_iff] using ht)
  have ht1 : 1 < T := by linarith
  have ht3 : 6*D.L < T*P.r := (div_lt_iff₀ P.hr).mp (by linarith)
  obtain ⟨S,hS,hs⟩ := grid_count hb P (show buffer P < T by linarith)
  obtain ⟨A⟩ := D.place_exists hb T
  obtain ⟨I,hI,hc'⟩ := A.finite_slots ht1
  obtain ⟨hin,hout⟩ := A.core (S := S) (I := I) hS hI
  refine ⟨A.allSites I S,A.separation hb hS hI,hin,hout,?_,?_⟩
  · have hchg := A.count_change hb (S := S) hS I
    have hcard : (I.card:ℝ) ≤ 2*area P.g/P.r*T := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ P.hr).mpr hc'
    have htC := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ht₄) ht'.le
    have hbnd := mul_le_mul_of_nonneg_left
      (hchg.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hb.1.le
    rw [← abs_of_pos hb.1,← abs_mul] at hbnd
    rw [abs_of_pos hb.1] at hbnd
    unfold C at htC
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hbnd,abs_le.mp hs,htC]
  have hcost := A.cost hb (S := S) (I := I) hS hI ht1 ht3 he
  have hH := (div_le_iff₀ hd).mp ht₅
  unfold H at hH
  linarith only [hcost,hH,mul_le_mul_of_nonneg_right hj ht'.le,
    congrArg (fun z => z*T) hε]

/-- The original finite recovery obligation (18) for every finite outer
intersection of defining half-planes, including redundant constraints. -/
theorem polygon_recovery {S : Surface ℝ} (hb : B.correct) (hs : S.correct B Real.sqrt) :
    PolygonTests18 B S.c := by
  intro g V hg hl hv d hd
  have he : V = area g := tendsto_nhds_unique (limit_iff.mp hl) (limit_iff.mp (grid_area g))
  obtain ⟨P,hc,hg'⟩ := make_poly hb hs.1 (interior_of_area hb hs) hg
  rw [← hg'] at he
  subst V
  obtain ⟨_,_,L,hL⟩ := polygon_sample hb P (by rw [hc]; exact hs.1) hv hd
  refine ⟨L,?_⟩
  intro T ht ht'
  obtain ⟨Y,_,_,_,hy,hd'⟩ := hL T ht ht'
  rw [delta] at hd'
  refine ⟨Y.toList.length,Y.toList,⟨Finset.nodup_toList _,rfl⟩,?_,?_,hd'⟩ <;>
    rw [natR_real,Finset.length_toList] <;> linarith only [abs_le.mp hy]

theorem recovery_upper {S : Surface ℝ} {F : ℕ → ℝ} (hb : B.correct)
    (hs : S.correct B Real.sqrt) (hm : ∀ n, minimum B n (F n)) :
    ∀ d : ℝ, 0 < d → PlanarLJ.Extraction.Eventually
      (fun n => excess B Real.sqrt F n < leading B Real.sqrt S + d) :=
  equation21 realField hb hs hm (polygon_recovery hb hs)
end PlanarLJ.Recovery
