import SlopeSector
import SlopeTail
import BodyMeasure
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

def directionCap : ℝ := 49733/10000 + 12/32^3

private def HasCap (B : Bulk ℝ) (ν : Pt) : Prop :=
  ∀ j, boxSum B.b (directionalMoment B ν) j ≤ directionCap

private theorem sector_cap {B : Bulk ℝ} (hb : B.correct) {ν : Pt}
    (hu : unit ν) (h : |2*B.b*ν.2| ≤ ν.1) : HasCap B ν := by
  have hb' := hb.2.1
  have he : vec B.b ν.1 (2*B.b*ν.2) = ν := by
    apply Prod.ext
    · rfl
    · simp only [vec]
      linarith only [congrArg (fun t : ℝ => t*ν.2) hb']
  have hn : 3*ν.1^2 + (2*B.b*ν.2)^2 = 3 := by
    unfold unit norm2 dot at hu
    linarith only [hu,congrArg (fun t : ℝ => t*ν.2^2) hb']
  have hw := chart_bound hb h hn
  rw [chartSum, he] at hw
  intro j
  have hh := wedge_tail hb hu (by decide : 1 ≤ 32) (by omega : 32 ≤ j+32)
  have hsub := positiveSubset (latticeBox B.b (j+32)) _ _ (latticeNodup hb.1 j)
    (fun _ hx => boxGrows _ (by omega : j ≤ j+32) hx)
    (fun p _ => directionalNonneg B ν p)
  change boxSum B.b (directionalMoment B ν) j ≤ boxSum B.b (directionalMoment B ν) (j+32) at hsub
  have hpos : (0:ℝ) ≤ 12 / ((j+32:ℕ):ℝ)^3 := by positivity
  rw [show (↑(32:ℕ):ℝ) = 32 by norm_num] at hh
  unfold directionCap
  linarith only [hw,hh,hpos,hsub]

private theorem spin_cap {B : Bulk ℝ} (hb : B.correct) (ν : Pt)
    (h : HasCap B (spin B.b ν)) : HasCap B ν := by
  intro j
  obtain ⟨i,hi⟩ := spunMoment hb ν j
  exact (hi i le_rfl).trans (h i)

private theorem reverse_cap {B : Bulk ℝ} (hb : B.correct) (ν : Pt)
    (h : HasCap B (opp ν)) : HasCap B ν := by
  apply spin_cap hb
  apply spin_cap hb
  apply spin_cap hb
  rwa [spinThree hb.2.1]

private theorem right_cap {B : Bulk ℝ} (hb : B.correct) {ν : Pt}
    (hu : unit ν) (hx : 0 ≤ ν.1) : HasCap B ν := by
  have hx' := congrArg (fun t : ℝ => t*ν.1) hb.2.1
  have h1 := spinUnit hb.2.1 hu
  by_cases h : |2*B.b*ν.2| ≤ ν.1
  · exact sector_cap hb hu h
  rw [abs_le] at h
  by_cases h' : ν.1 < 2*B.b*ν.2
  · have h2 := spinUnit hb.2.1 h1
    apply spin_cap hb
    apply spin_cap hb
    apply reverse_cap hb
    apply sector_cap hb ((oppNorm _).trans h2)
    rw [spinSecond hb.2.1]
    simp only [opp,csub,spin,abs_le]
    constructor <;> linarith only [hx,hx',h']
  · have hn : 2*B.b*ν.2 < -ν.1 := lt_of_not_ge fun hn => h ⟨hn,le_of_not_gt h'⟩
    apply spin_cap hb
    apply sector_cap hb h1
    simp only [spin,abs_le]
    constructor <;> linarith only [hx,hx',hn]

/-- Global directional estimate at every cutoff. Rotation of a finite
box is handled by comparison with a larger box, never by an equality. -/
theorem directional_cap {B : Bulk ℝ} (hb : B.correct) {ν : Pt} (hu : unit ν)
    (j : ℕ) : boxSum B.b (directionalMoment B ν) j ≤ directionCap := by
  rcases le_total 0 ν.1 with hx|hx
  · exact right_cap hb hu hx j
  exact reverse_cap hb ν (right_cap hb ((oppNorm _).trans hu) (neg_nonneg.mpr hx)) j

theorem direction_numeric {B : Bulk ℝ} (hb : B.correct) :
    directionCap < 4*B.b*(7179/5000) := by
  have h : (34641:ℝ)/40000 < B.b := by nlinarith [hb.1,hb.2.1]
  unfold directionCap
  linarith

/-- The infinite frozen tension is bounded independently of any
assumption about the existence of a relaxed surface law. -/
theorem frozen_cap {B : Bulk ℝ} (hb : B.correct) {ν : Pt} (hu : unit ν) :
    ∃ D : ℝ, Model.limit (boxSum B.b (directionalMoment B ν)) D ∧
      D ≤ directionCap ∧ D/(4*B.b) < 7179/5000 := by
  obtain ⟨D,hD,_,hd⟩ := boundedBoxes realField (directionalNonneg B ν) (directional_cap hb hu)
  refine ⟨D,hD,hd, (div_lt_iff₀ (by linarith [hb.1])).mpr ?_⟩
  linarith [direction_numeric hb]

theorem tension_cap {B : Bulk ℝ} (hb : B.correct) {c : Pt → ℝ}
    (hc : CellLaw B Real.sqrt c) {ν : Pt} (hu : unit ν) :
    c ν < 7179/5000 := by
  obtain ⟨D,M,hD,_,h,_,_⟩ := equation20 realField hb hu hc
  have hd : D ≤ directionCap := le_of_tendsto (limit_iff.mp hD)
    (Filter.Eventually.of_forall (directional_cap hb hu))
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (h.trans hd) (direction_numeric hb)) (by linarith [hb.1])

theorem wulff_cap {B : Bulk ℝ} (hb : B.correct) {c : Pt → ℝ}
    (hc : CellLaw B Real.sqrt c) {x : Pt} (hx : wulff c x) :
    Real.sqrt (norm2 x) < 7179/5000 := by
  let r := Real.sqrt (norm2 x)
  have he : r^2 = norm2 x := Real.sq_sqrt (normNonnegative _)
  by_cases h : r = 0
  · change r < _
    rw [h]
    norm_num
  have hu : unit (scale r⁻¹ x) := by
    rw [unit,normScale,← he,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h)]
  have hdot : dot x (scale r⁻¹ x) = r := by
    calc
      _ = r⁻¹ * norm2 x := by simp only [scale,dot,norm2]; ring
      _ = r := by rw [← he]; field_simp
  exact hdot.symm.trans_lt ((hx _ hu).trans_lt (tension_cap hb hc hu))

def circumRadius (c : Pt → ℝ) :=
  sSup ((fun x : Pt => Real.sqrt (norm2 x)) '' {x | wulff c x})

/-- The literal supremum is attained and strictly below the bound. -/
theorem circumradius_cap {B : Bulk ℝ} (hb : B.correct) {c : Pt → ℝ}
    (hc : CellLaw B Real.sqrt c) (ne : ∃ x, wulff c x) :
    0 ≤ circumRadius c ∧ circumRadius c < 7179/5000 := by
  let f : Pt → ℝ := fun x => Real.sqrt (norm2 x)
  have hcont : Continuous f := by unfold f norm2 dot; fun_prop
  obtain ⟨x,hx,hmax⟩ := (compact_wulff c).exists_isMaxOn ne hcont.continuousOn
  have hm : IsGreatest (f '' {p | wulff c p}) (f x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  have hr : circumRadius c = f x := hm.csSup_eq
  rw [hr]
  exact ⟨Real.sqrt_nonneg _,wulff_cap hb hc hx⟩

end PlanarLJ.RealCheck
