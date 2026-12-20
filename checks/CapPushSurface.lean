import CapPushOrder
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {t : Pt}

theorem Link.norm {a b h k p q : ℝ} (hl : Link a b h k p q) (hk : k = 1/2) :
    a^2 + b^2 = h^2 := by
  rw [(hl.factor hk).1,(hl.factor hk).2]
  by_cases hz : h = 0
  · simp [hz]
  linear_combination h^2*(hl.active hz).2

theorem Gradient.size_measurable (G : Gradient μ z) : Measurable G.size := by
  unfold Gradient.size
  have ha := G.a.measurable
  have hb := G.b.measurable
  have hc := G.c.measurable
  have hd := G.d.measurable
  fun_prop

namespace Interface

structure Jump (I : Interface G) (t : Pt) : Prop where
  size : 0 < G.size t
  half : I.average t = 1/2
  phase : unit (I.phase t)
  normal : unit (I.normal t)
  active : I.x.d t ≠ 0 ∨ I.y.d t ≠ 0
  ax : G.a.d t = I.x.d t * (I.phase t).1
  bx : G.b.d t = I.x.d t * (I.phase t).2
  cy : G.c.d t = I.y.d t * (I.phase t).1
  dy : G.d.d t = I.y.d t * (I.phase t).2

theorem size_eq (I : Interface G) :
    ∀ᵐ t ∂μ, t ∈ I.rim → G.size t = √(I.x.d t ^ 2 + I.y.d t ^ 2) := by
  filter_upwards [I.law] with t ht h
  rw [Gradient.size,add_assoc (_ + _) (_ ^ 2) (_ ^ 2),ht.1.norm h,ht.2.norm h]

theorem inactive (I : Interface G) :
    ∀ᵐ t ∂μ, t ∉ I.rim → I.x.d t = 0 ∧ I.y.d t = 0 := by
  filter_upwards [I.law] with t ht h
  exact ⟨of_not_not fun hn => h (ht.1.active hn).1,of_not_not fun hn => h (ht.2.active hn).1⟩

/-- Variation of the occupation is exactly the restriction of the full
gradient variation to the part with symmetric average one half. -/
theorem perimeter_eq (I : Interface G) :
    I.perimeter = μ.withDensity (fun t => ENNReal.ofReal √(I.x.d t ^ 2 + I.y.d t ^ 2)) := by
  rw [perimeter,Gradient.variation,restrict_withDensity I.rim_meas,
    ← withDensity_indicator I.rim_meas]
  apply withDensity_congr_ae
  filter_upwards [I.size_eq,I.inactive] with t ht hi
  by_cases h : t ∈ I.rim
  · rw [Set.indicator_of_mem h,ht h]
  simp [Set.indicator_of_notMem h,(hi h).1,(hi h).2]

theorem ae {P : Pt → Prop} (I : Interface G) (h : ∀ᵐ t ∂μ, P t) :
    ∀ᵐ t ∂I.perimeter, P t :=
  ae_restrict_of_ae ((withDensity_absolutelyContinuous μ _).ae_le h)

theorem ae_rim (I : Interface G) : ∀ᵐ t ∂I.perimeter, t ∈ I.rim :=
  ae_restrict_mem I.rim_meas

theorem ae_size (I : Interface G) : ∀ᵐ t ∂I.perimeter, 0 < G.size t := by
  apply ae_restrict_of_ae
  apply (ae_withDensity_iff G.size_measurable.ennreal_ofReal).mpr
  exact Eventually.of_forall fun _ ht => ENNReal.ofReal_pos.mp (pos_of_ne_zero ht)

theorem jump (I : Interface G) : ∀ᵐ t ∂I.perimeter, I.Jump t := by
  filter_upwards [I.ae I.law,I.ae I.size_eq,I.ae_rim,I.ae_size] with t hl he hk hs
  have hn : I.x.d t ≠ 0 ∨ I.y.d t ≠ 0 := by
    by_contra! h
    simp [he hk,h.1,h.2] at hs
  have hu : unit (I.phase t) := hn.elim (fun h => (hl.1.active h).2) (fun h => (hl.2.active h).2)
  refine ⟨hs,hk,hu,?_,hn,(hl.1.factor hk).1,(hl.1.factor hk).2,
    (hl.2.factor hk).1,(hl.2.factor hk).2⟩
  have hh : G.size t ^ 2 = I.x.d t ^ 2 + I.y.d t ^ 2 := by
    rw [he hk,Real.sq_sqrt (by positivity)]
  simp only [unit,norm2,dot,normal]
  field_simp
  nlinarith only [hh]

theorem Jump.first {I : Interface G} (h : I.Jump t) :
    I.x.d t = G.size t * (I.normal t).1 := (mul_div_cancel₀ _ h.size.ne').symm

theorem Jump.second {I : Interface G} (h : I.Jump t) :
    I.y.d t = G.size t * (I.normal t).2 := (mul_div_cancel₀ _ h.size.ne').symm

theorem normal_measurable (I : Interface G) : Measurable I.normal :=
  (I.x.measurable.div G.size_measurable).prodMk (I.y.measurable.div G.size_measurable)

end Interface
end Chain
end PlanarLJ.Cap.Push
