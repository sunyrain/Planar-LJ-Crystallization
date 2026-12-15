import RealSelection

/- Connect the geometric statements in Sections 4 and 5 to the exact
   real-number goals in the archived R2.3 code. The construction of
   recovery samples and the BV lower bound are explicit hypotheses. -/
open MeasureTheory Filter Topology Set PlanarLJ.Model PlanarLJ.Analysis
noncomputable section
namespace PlanarLJ.RealCheck
open Classical

abbrev Samples := ℝ → Config ℝ

def excessPerLength (B : Bulk ℝ) (Y : Samples) (t : ℝ) :=
  (energy B (Y t) - ((Y t).length : ℝ) * eStar B) / t

/-- Epsilon form of the upper limit inequality for large real dilations. -/
def Upper (B : Bulk ℝ) (Y : Samples) (q : ℝ) :=
  ∀ d : ℝ, 0 < d → ∀ᶠ t in atTop, excessPerLength B Y t ≤ q+d

def perp (ν : Pt) : Pt := (-ν.2, ν.1)

def rectSet (ν : Pt) (p : ℝ) : Set Pt :=
  {x | |dot x ν| ≤ 1/2 ∧ |dot x (perp ν)| ≤ p/2}

/-- A sequence of separated tests, with bounded rescaled support and a single
unrotated label in the limiting rectangle. Only positive large t is relevant. -/
def RectLimit (ν : Pt) (p : ℝ) (Y : Samples) : Prop :=
  (∃ R : ℝ, ∀ᶠ t in atTop, Sep (855/1000) (Y t) ∧
    ∀ x ∈ Y t, dist x 0 ≤ R*t) ∧
  Tendsto (fun t => (∫ x : Pt, ‖asComplex (label Real.sqrt 1 0 (Y t) (scale t x))
    - (rectSet ν p).indicator (fun _ => (1:ℂ)) x‖)) atTop (𝓝 0)

def RectangleLower15 (B : Bulk ℝ) : Prop :=
  ∀ ν, unit ν → ∀ p : ℝ, 0 < p → ∀ Y, RectLimit ν p Y →
    ∀ d : ℝ, 0 < d → ∀ᶠ t in atTop, 2*p+2 ≤ 6*excessPerLength B Y t+d

def RectangleRecovery18 (B : Bulk ℝ) (c : Pt → ℝ) : Prop :=
  ∀ ν, unit ν → ∀ p : ℝ, 0 < p → ∃ Y, RectLimit ν p Y ∧
    Upper B Y (p*(c ν + c (opp ν)) + (c (perp ν)+c (opp (perp ν))))

theorem rectangle_of_15_18 {B : Bulk ℝ} {c : Pt → ℝ}
    (lower : RectangleLower15 B) (upper : RectangleRecovery18 B c) :
    RectangleComparison c := by
  intro ν hν
  let w := c (perp ν)+c (opp (perp ν))
  refine ⟨w,fun p hp => ?_⟩
  obtain ⟨Y,hy,hu⟩ := upper ν hν p hp
  let a := p*(c ν + c (opp ν)) + w
  refine ⟨p,a,le_rfl,?_,le_rfl⟩
  by_contra! h
  let d := (2*p+2 - 6*a)/8
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨t,hl,hr⟩ := ((lower ν hν p hp Y hy d hd).and (hu d hd)).exists
  change excessPerLength B Y t ≤ a + d at hr
  unfold d at hl hr
  linarith

/-- Oriented endpoints, exterior normal and physical length of a polygon edge. -/
structure Side where
  a : Pt
  b : Pt
  ν : Pt
  len : ℝ

def Active (c : Pt → ℝ) (e : Side) :=
  unit e.ν ∧ 0 < e.len ∧ csub e.b e.a = scale e.len (perp e.ν) ∧ dot e.a e.ν = c e.ν

theorem edge_cost {c : Pt → ℝ} {e : Side} (h : Active c e) :
    e.len*c e.ν = cross e.a e.b := by
  obtain ⟨_,_,he,hn⟩ := h
  rw [← hn]
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [csub,scale,perp] at hx hy
  unfold cross dot
  linarith only [congrArg (fun x => e.a.1*x) hy, congrArg (fun x => e.a.2*x) hx]

def area (g : Pt → ℝ) := volume.real {x | wulff g x}

theorem grid_area (g : Pt → ℝ) : Model.limit (areaGrid g) (area g) := by
  have h : test (fun _ : Pt => (1:ℝ)) :=
    (test_iff _).mpr ⟨⟨1,fun _ => by simp⟩,continuous_const⟩
  have hh := weighted_limit (compact_wulff g) (convex_wulff g) h
  simpa [area, areaGrid, setIntegral_const] using hh

/-- Use the shoelace formula for the actual oriented polygon, its active edge
conditions and the two estimates in (18). No final energy constant occurs here. -/
def OuterRecovery18 (B : Bulk ℝ) (c : Pt → ℝ) : Prop :=
  ∀ g, FiniteOuter c g → 0 < area g →
    ∃ (n : ℕ) (e : Fin n → Side) (Y : Samples),
      (∀ i, Active c (e i)) ∧ (∑ i, cross (e i).a (e i).b) = 2*area g ∧
      (∀ᶠ t in atTop, (Y t).Nodup) ∧
      Tendsto (fun t => ((Y t).length:ℝ) / t^2) atTop (𝓝 (area g / B.b)) ∧
      Upper B Y (∑ i, (e i).len*c (e i).ν)

theorem polygon_of_18 {B : Bulk ℝ} {c : Pt → ℝ}
    (hB : B.correct) (h : OuterRecovery18 B c) : PolygonTests18 B c := by
  intro g V hg hv hp d hd
  have he : V = area g := tendsto_nhds_unique (limit_iff.mp hv) (limit_iff.mp (grid_area g))
  subst V
  obtain ⟨n,e,Y,ha,hs,hn,hcount,hu⟩ := h g hg hp
  have eq : (∑ i, (e i).len*c (e i).ν) = 2*area g :=
    (Finset.sum_congr rfl (fun i _ => edge_cost (ha i))).trans hs
  rw [eq] at hu
  have hlim := hcount.const_mul B.b
  rw [mul_div_cancel₀ _ hB.1.ne'] at hlim
  have ht := Metric.tendsto_nhds.mp hlim d hd
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hn.and (ht.and (hu d hd)))
  refine ⟨L,fun t hlt hpos => ?_⟩
  obtain ⟨hnd, hc, hub⟩ := hL t hlt
  rw [Real.dist_eq, abs_lt, ← mul_div_assoc] at hc
  refine ⟨(Y t).length,Y t,⟨hnd,rfl⟩,?_⟩
  rw [natR_real]
  unfold excessPerLength at hub
  refine ⟨?_,?_,(div_le_iff₀ hpos).mp hub⟩
  · exact (le_div_iff₀ (by positivity : (0:ℝ) < t^2)).mp (by linarith)
  · exact (div_le_iff₀ (by positivity : (0:ℝ) < t^2)).mp (by linarith)

end PlanarLJ.RealCheck
