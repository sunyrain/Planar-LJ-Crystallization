import GlueBridge
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open MeasureTheory Set
open scoped Pointwise

/-! A finite outer approximation. Redundant inequalities, including
ones touching just a vertex, are allowed. -/
structure Poly where
  c : Pt → ℝ
  g : Pt → ℝ
  F : Finset Pt
  r : ℝ
  R : ℝ
  hr : 0 < r
  hR : 1 ≤ R
  normal : ∀ ν ∈ F, unit ν
  price : ∀ ν ∈ F, r ≤ c ν ∧ c ν ≤ 2
  planes : ∀ x, wulff g x ↔ ∀ ν ∈ F, dot x ν ≤ c ν
  bound : ∀ x, wulff g x → Real.sqrt (norm2 x) ≤ R

theorem make_poly {B : Bulk ℝ} {c g : Pt → ℝ}
    (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) (hg : FiniteOuter c g) :
    ∃ P : Poly, P.c = c ∧ P.g = g := by
  classical
  obtain ⟨L,hL⟩ := hg
  obtain ⟨t,ht,hl⟩ := hi
  obtain ⟨M,hM⟩ := wulffBounded g
  let F := L.toFinset.filter (fun ν => unit ν)
  have hm (ν : Pt) : ν ∈ F ↔ ν ∈ L ∧ unit ν := by simp [F]
  refine ⟨⟨c,g,F,t,Real.sqrt |M|+1,ht,by linarith [Real.sqrt_nonneg |M|],
    fun ν h => ((hm ν).mp h).2,?_,?_,?_⟩,rfl,rfl⟩
  · intro ν h
    have hu := ((hm ν).mp h).2
    constructor <;> linarith [hl ν hu,tension_cap hb hc hu]
  · intro x
    rw [hL]
    exact ⟨fun h ν hν => h ν ((hm ν).mp hν).1 ((hm ν).mp hν).2,
      fun h ν hν hu => h ν ((hm ν).mpr ⟨hν,hu⟩)⟩
  intro x h
  exact (Real.sqrt_le_sqrt ((hM _ h).le.trans (le_abs_self _))).trans
    (by linarith)

def dilateP (P : Poly) (T : ℝ) : Set Pt :=
  {x | ∀ ν ∈ P.F, dot x ν ≤ T*P.c ν}

theorem poly_nonempty (P : Poly) : P.F.Nonempty := by
  by_contra! h
  have hx : wulff P.g (P.R+1,0) := (P.planes _).mpr (fun v hv => False.elim (h ⟨v,hv⟩))
  have hh := P.bound _ hx
  rw [show norm2 (P.R+1,0) = (P.R+1)^2 by simp [norm2,dot,pow_two],
    Real.sqrt_sq (by linarith [P.hR])] at hh
  linarith

theorem poly_dilate (P : Poly) {T : ℝ} (ht : 0 < T) :
    dilateP P T = T • {x | wulff P.g x} := by
  ext x
  constructor
  · intro hx
    refine ⟨T⁻¹ • x,(P.planes _).mpr ?_,smul_inv_smul₀ ht.ne' x⟩
    intro ν hν
    have he : dot (T⁻¹ • x) ν = dot x ν / T := by simp [dot]; ring
    rw [he,div_le_iff₀ ht,mul_comm]
    exact hx ν hν
  rintro ⟨z,hz,rfl⟩ ν hν
  rw [show dot (T • z) ν = T*dot z ν by simp [dot]; ring]
  exact mul_le_mul_of_nonneg_left ((P.planes z).mp hz ν hν) ht.le

theorem dilate_compact (P : Poly) {T : ℝ} (ht : 0 < T) : IsCompact (dilateP P T) := by
  rw [poly_dilate P ht]
  exact (compact_wulff _).image (continuous_const.smul continuous_id')

theorem dilate_area (P : Poly) {T : ℝ} (ht : 0 < T) :
    volume.real (dilateP P T) = T^2*area P.g := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  unfold Measure.real area
  rw [poly_dilate P ht,Measure.addHaar_smul_of_nonneg volume ht.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [Pt,Module.finrank_prod,Measure.real]

theorem dilate_radius {P : Poly} {T : ℝ} (ht : 0 < T) {x : Pt}
    (hx : x ∈ dilateP P T) : Real.sqrt (norm2 x) ≤ P.R*T := by
  rw [poly_dilate P ht] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  change Real.sqrt (norm2 (scale T z)) ≤ _
  rw [normScale, Real.sqrt_mul (sq_nonneg T),Real.sqrt_sq ht.le,mul_comm]
  exact mul_le_mul_of_nonneg_right (P.bound z hz) ht.le

theorem dilate_proj {P : Poly} {T : ℝ} (ht : 0 < T) {x ν : Pt}
    (hx : x ∈ dilateP P T) (hu : unit ν) :
    |dot x ν| ≤ P.R*T ∧ |cross ν x| ≤ P.R*T := by
  have h := dilate_radius ht hx
  refine ⟨(unit_dot hu x).trans h,?_⟩
  rw [← coord_fst]
  exact (unit_dot (unit_perp hu) x).trans h

theorem frame_change {ν : Pt} (hu : unit ν) (w x : Pt) :
    dot x w = dot x ν * dot ν w + cross ν x * cross ν w := by
  calc
    _ = norm2 ν * dot x w := by rw [show norm2 ν = 1 from hu,one_mul]
    _ = _ := by unfold norm2 dot cross; ring

theorem same_frame {ν : Pt} (hu : unit ν) {x y : Pt} {a : ℝ} (ha : 0 ≤ a)
    (h₁ : |dot x ν-dot y ν| ≤ a) (h₂ : |cross ν x-cross ν y| ≤ a)
    {w : Pt} (hw : unit w) : |dot x w-dot y w| ≤ 2*a := by
  have hd : d2 x y ≤ 2*a*(2*a) := by
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at h₃ h₄
    linarith only [frame hu x y,h₃,h₄,sq_nonneg a]
  exact abs_le.mpr (projections (frame hw) (by positivity) hd).1

theorem absolute_unit {P : Poly} {ν : Pt} (h : ν ∈ P.F) : 0 < P.c ν :=
  P.hr.trans_le (P.price ν h).1

end PlanarLJ.RealCheck
