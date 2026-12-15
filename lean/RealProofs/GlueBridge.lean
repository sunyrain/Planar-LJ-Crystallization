import GlueScale
import DirectionalCap
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


/-- Direct positive surface tension from a bulk comparison.
The recovery construction of (18) is not used. -/
theorem tension_interval {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) {ν : Pt} (hu : unit ν) :
    89/262 ≤ c ν ∧ c ν < 7179/5000 :=
  ⟨cell_tension_floor K hb hu (hc ν hu),tension_cap hb hc hu⟩

theorem unit_opp {ν : Pt} (hu : unit ν) : unit (opp ν) := by
  simpa [opp,unit,norm2,dot] using hu

/-- All positive aspect ratios and the actual end tensions. -/
theorem rectangular_sum {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) {ν : Pt} (hu : unit ν)
    {p : ℝ} (hp : 0 ≤ p) :
    (89/131)*(p+1) ≤ p*(c ν+c (opp ν))+(c (perp ν)+c (opp (perp ν))) := by
  have h (v : Pt) (hv : unit v) : 89/131 ≤ c v+c (opp v) := by
    linarith only [(tension_interval hb K hc hv).1,(tension_interval hb K hc (unit_opp hv)).1]
  linarith only [mul_le_mul_of_nonneg_left (h ν hu) hp,h _ (unit_perp hu)]

theorem rectangle_direct {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) : RectangleComparison c := by
  intro ν hu
  refine ⟨c (perp ν)+c (opp (perp ν)),?_⟩
  intro L hL
  exact ⟨L,89/131*(L+1),le_rfl,by linarith,rectangular_sum hb K hc hu hL.le⟩

theorem interior_direct {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) : InteriorBound c :=
  ⟨89/524,by norm_num,fun _ hu => by linarith only [(tension_interval hb K hc hu).1]⟩

theorem disk_direct {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) {x : Pt}
    (hx : Real.sqrt (norm2 x) ≤ 89/262) : wulff c x := by
  intro ν hu
  exact (le_abs_self _).trans ((unit_dot hu x).trans (hx.trans (tension_interval hb K hc hu).1))

theorem radius_direct {B : Bulk ℝ} (hb : B.correct) (K : Comparison B Real.sqrt)
    {c : Pt → ℝ} (hc : CellLaw B Real.sqrt c) :
    89/262 ≤ circumRadius c ∧ circumRadius c < 7179/5000 := by
  let x : Pt := (89/262,0)
  have he : Real.sqrt (norm2 x) = 89/262 := by
    rw [show norm2 x = (89/262)^2 by norm_num [norm2,dot,x]]
    exact Real.sqrt_sq (by norm_num)
  have hx := disk_direct hb K hc he.le
  refine ⟨?_,(circumradius_cap hb hc ⟨x,hx⟩).2⟩
  rw [← he]
  unfold circumRadius
  refine le_csSup ?_ ⟨x,hx,rfl⟩
  refine ⟨7179/5000,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (wulff_cap hb hc hy).le

end PlanarLJ.RealCheck
