import CapTraceScale
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Trace

open Classical Metric
variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer} {μ : Measure Pt} {A D : Set Pt}
  {q : ℝ}

open Rim
variable {z : Pt → Pt} {V : View} {a : ℝ}

/-- The pure continuum data at exterior points. The density can be
the support function even when the directional price is larger. -/
def Exterior (c : Pt → ℝ) (z : Pt → Pt) (D : Set Pt) (μ : Measure Pt) :=
  ∀ᵐ x ∂μ, x ∉ D ∧ ∃ V : View, V.p = x ∧ V.Trace z ∧
    ∃ a : ℝ, 0 < a ∧ a ≤ c V.ν ∧ Density μ V a

def Testable (B : Bulk ℝ) (Y : ℕ → Layer) (V : View) :=
  ∀ η ℓ : ℝ, 0 < η → η ≤ 1 → 0 < ℓ →
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ w : Window,
      w.r = r ∧ w.ν = V.ν ∧ w.slack = ℓ*r ∧
      (∀ x, w.mask.f x ≠ 0 → V.radial x < (1+η)*r/2) ∧ Fits B Y w

theorem Density.fine [IsFiniteMeasure μ] (hd : Density μ V a) (ha : 0 < a)
    (hc : a ≤ c V.ν) (ht : Testable B Y V) (hk : IsCompact A) (hx : V.p ∉ A)
    (hq : 0 < q) (hq' : q < 1) : Fine B c Y μ A q V.p := by
  intro ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hx)
  have hl := zoom (by positivity : 0 < 1+q/4)
  have hh := tendsto_nhdsWithin_iff.mp hl
  have hi := ht (q/4) (q/4*a) (by positivity) (by linarith) (by positivity)
  have hr₀ : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h₁,h₂,hu,hp,w,hw,hν,hs,hv,hf⟩ :=
    (hr₀.and
    ((hh.1.eventually_lt_const hε).and ((hh.1.eventually_lt_const hδ).and
    ((hl.eventually (hd.enlargement ha)).and ((hd.rebate ha hq hq').and hi))))).exists
  let b := (1+q/4)*r
  have hvis (x) (hx : w.mask.f x ≠ 0) : x ∈ square V b := (hv x hx).le
  refine ⟨⟨w,hf,V.p,b,square V b,square_closed _ _,square_open _ (by unfold b; positivity),
    square_contained _ _,?_,hvis,hu,?_⟩,h₁.le,rfl⟩
  · intro x hx'
    by_contra hne
    have he := Metric.mem_closedBall.mp (square_contained V b (hvis x hne))
    exact hball (Metric.mem_ball.mpr (he.trans_lt h₂)) hx'
  rw [hw,hν,hs]
  exact hp.trans (sub_le_sub (mul_le_mul_of_nonneg_left hc hr.le) le_rfl)

/-- One-sided traces with the correct square density are sufficient.
The finite window selection can avoid any prescribed compact interior set. -/
theorem Exterior.boundary [IsFiniteMeasure μ] (h : Exterior c z D μ)
    (ht : ∀ V : View, V.Trace z → Testable B Y V) :
    Boundary B c Y D (μ.real Set.univ) := by
  apply Trace.boundary
  intro A ha hk q hq hq'
  filter_upwards [h] with x hx
  obtain ⟨hx,V,rfl,hv,a,ha',hc,hd⟩ := hx
  exact hd.fine ha' hc (ht V hv) hk (fun he => hx (ha he)) hq hq'

end Trace

end PlanarLJ.Cap
