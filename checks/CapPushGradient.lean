import CapPushRank
import CapPushDensity
import CapPushScalar
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

/-- A derivative recorded with respect to one common finite measure.
The chosen sign is the one in Carries. -/
structure Entry (μ : Measure Pt) (v : Pt) (f : Pt → ℝ) where
  d : Pt → ℝ
  measurable : Measurable d
  bounded : MemLp d ⊤ μ
  action : Carries μ v f d

structure Gradient (μ : Measure Pt) (z : Pt → Pt) where
  a : Entry μ e₁ (Prod.fst ∘ z)
  b : Entry μ e₁ (Prod.snd ∘ z)
  c : Entry μ e₂ (Prod.fst ∘ z)
  d : Entry μ e₂ (Prod.snd ∘ z)

variable {μ ν ρ : Measure Pt} {v : Pt} {f : Pt → ℝ} {z : Pt → Pt} {C : ℝ} {K : Set Pt}

theorem Entry.integrable [IsFiniteMeasure μ] (A : Entry μ v f) : Integrable A.d μ :=
  A.bounded.integrable le_top

private theorem rn_bound [IsFiniteMeasure ρ] (h : μ ≤ ρ) :
    ∀ᵐ x ∂ρ, (μ.rnDeriv ρ x).toReal ≤ 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

private theorem density_bound [IsFiniteMeasure ρ] (hμ : μ ≤ ρ) (hν : ν ≤ ρ) :
    MemLp (Riesz.density μ ν ρ) ⊤ ρ := by
  apply memLp_top_of_bound (Riesz.density_measurable _ _ _).aestronglyMeasurable 1
  filter_upwards [rn_bound hμ,rn_bound hν] with x hx hy
  rw [Real.norm_eq_abs,Riesz.density]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans hx,
    (sub_le_self _ ENNReal.toReal_nonneg).trans hy⟩

private theorem entry_source (hi : Integrable f) (hv : Variation f C)
    (he : v = e₁ ∨ v = e₂) :
    ∃ σ : Measure Pt, IsFiniteMeasure σ ∧
      ∀ ρ : Measure Pt, IsFiniteMeasure ρ → σ ≤ ρ → Nonempty (Entry ρ v f) := by
  have hl (g : Riesz.smoothSpace) (r : ℝ) (hr : ∀ x, |g.val x| ≤ r) :
      Riesz.derivative hi v g ≤ |C| * r := by
    have h₀ := mul_le_mul_of_nonneg_right (le_abs_self C) ((abs_nonneg _).trans (hr 0))
    obtain ⟨hx,hy⟩ := Riesz.derivative_bound hi hv g r hr
    rcases he with rfl|rfl
    · exact (le_abs_self _).trans (hx.trans h₀)
    exact (le_abs_self _).trans (hy.trans h₀)
  obtain ⟨α,β,hα,hβ,hd⟩ := Riesz.signed (Riesz.derivative hi v) (abs_nonneg C) hl
  refine ⟨α+β,inferInstance,fun ρ _ hρ => ?_⟩
  have ha : α ≤ ρ := (Measure.le_add_right le_rfl).trans hρ
  have hb : β ≤ ρ := (Measure.le_add_left le_rfl).trans hρ
  refine ⟨Riesz.density α β ρ,Riesz.density_measurable _ _ _,density_bound ha hb,?_⟩
  intro φ hφ
  exact (hd (Riesz.bundle hφ)).trans (Riesz.density_integral
    (Measure.absolutelyContinuous_of_le ha) (Measure.absolutelyContinuous_of_le hb)
    hφ.smooth.continuous hφ.cpt).2.symm

theorem gradient (H : Profile K C z) (hz : Integrable z) :
    ∃ μ : Measure Pt, IsFiniteMeasure μ ∧ Nonempty (Gradient μ z) := by
  obtain ⟨α,hα,ha⟩ := entry_source hz.fst H.first (Or.inl rfl)
  obtain ⟨β,hβ,hb⟩ := entry_source hz.snd H.second (Or.inl rfl)
  obtain ⟨γ,hγ,hc⟩ := entry_source hz.fst H.first (Or.inr rfl)
  obtain ⟨δ,hδ,hd⟩ := entry_source hz.snd H.second (Or.inr rfl)
  let M := α+β+(γ+δ)
  obtain ⟨a⟩ := ha M inferInstance (Measure.le_add_right (Measure.le_add_right le_rfl))
  obtain ⟨b⟩ := hb M inferInstance (Measure.le_add_right (Measure.le_add_left le_rfl))
  obtain ⟨c⟩ := hc M inferInstance (Measure.le_add_left (Measure.le_add_right le_rfl))
  obtain ⟨d⟩ := hd M inferInstance (Measure.le_add_left (Measure.le_add_left le_rfl))
  exact ⟨M,inferInstance,⟨a,b,c,d⟩⟩

private theorem coords (H : Profile K C z) :
    ∀ᵐ x, ((z x).1 = 0 ∧ (z x).2 = 0) ∨ (z x).1^2 + (z x).2^2 = 1 := by
  filter_upwards [H.values] with x hx
  rcases hx.1 with hx|hx
  · rw [hx]
    exact Or.inl ⟨rfl,rfl⟩
  exact Or.inr (by rw [sq,sq]; exact hx)

theorem Gradient.rank [IsFiniteMeasure μ] (G : Gradient μ z)
    (H : Profile K C z) (hz : Integrable z) :
    ∀ᵐ x ∂μ, G.a.d x * G.d.d x - G.b.d x * G.c.d x = 0 := by
  have h := coords H
  have hb : ∀ᵐ x, |(z x).1| ≤ 1 ∧ |(z x).2| ≤ 1 := by
    filter_upwards [h] with x hx
    rcases hx with hx|hx
    · simp [hx.1,hx.2]
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  exact rank_one ⟨hz.fst,hb.mono (fun _ hh => hh.1)⟩ ⟨hz.snd,hb.mono (fun _ hh => hh.2)⟩ h
    G.a.action G.b.action G.c.action G.d.action G.a.bounded G.b.bounded G.c.bounded G.d.bounded

end Chain
end PlanarLJ.Cap.Push
