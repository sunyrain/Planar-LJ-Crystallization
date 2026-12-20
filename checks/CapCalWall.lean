import CapCalPhase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {S : Surface ℝ} {q : Pt} {T : Pt → Pt}

/-- Identify the solid trace on a constant phase using the uniqueness
of scalar test densities for the two occupation derivatives. -/
theorem phase_on_wall [IsFiniteMeasure μ] (I : Interface G)
    (hq : unit q) (hp : ∀ᵐ x, z x = origin ∨ z x = q) :
    ∀ᵐ x ∂I.perimeter, I.phase x = q := by
  have h₁ : (fun x => solid z x*q.1) =ᵐ[volume] (Prod.fst ∘ z) := by
    filter_upwards [hp] with x hx
    rcases hx with hx|hx
    · simp [hx,solid,origin,norm2,dot]
    simp [hx,solid,show norm2 q = 1 from hq]
  have h₂ : (fun x => solid z x*q.2) =ᵐ[volume] (Prod.snd ∘ z) := by
    filter_upwards [hp] with x hx
    rcases hx with hx|hx
    · simp [hx,solid,origin,norm2,dot]
    simp [hx,solid,show norm2 q = 1 from hq]
  have ha := (I.x.action.mul_const q.1).unique G.a.action
    (I.x.integrable.mul_const _) G.a.integrable h₁
  have hb := (I.x.action.mul_const q.2).unique G.b.action
    (I.x.integrable.mul_const _) G.b.integrable h₂
  have hc := (I.y.action.mul_const q.1).unique G.c.action
    (I.y.integrable.mul_const _) G.c.integrable h₁
  have hd := (I.y.action.mul_const q.2).unique G.d.action
    (I.y.integrable.mul_const _) G.d.integrable h₂
  filter_upwards [I.jump,I.ae ha,I.ae hb,I.ae hc,I.ae hd] with x hj h₁ h₂ h₃ h₄
  rcases hj.active with hn|hn
  · exact Prod.ext (mul_left_cancel₀ hn (hj.ax.symm.trans h₁.symm))
      (mul_left_cancel₀ hn (hj.bx.symm.trans h₂.symm))
  exact Prod.ext (mul_left_cancel₀ hn (hj.cy.symm.trans h₃.symm))
    (mul_left_cancel₀ hn (hj.dy.symm.trans h₄.symm))

private theorem wall_tests (hz : Continuum.Field B I) (hT : ContDiff ℝ ∞ T) :
    ∃ φ : Pt → ℝ, Test φ ∧ (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) ∧
      Test (fun x => φ x * (T x).1) ∧ Test (fun x => φ x * (T x).2) ∧
      (fun x => solid z x * divergence T x) =ᵐ[volume]
        (fun x => solid z x * diff e₁ (fun y => φ y * (T y).1) x +
          solid z x * diff e₂ (fun y => φ y * (T y).2) x) := by
  obtain ⟨K,_,hk,hp⟩ := hz.bounded
  have ht := mask_test hk 0
  refine ⟨mask K 0,ht,mask_range K 0,⟨ht.smooth.mul hT.fst,ht.cpt.mul_right⟩,
    ⟨ht.smooth.mul hT.snd,ht.cpt.mul_right⟩,?_⟩
  filter_upwards [hp.values] with x hx
  by_cases h : x ∈ K
  · have ha : (fun y => mask K 0 y * (T y).1) =ᶠ[𝓝 x] (Prod.fst ∘ T) := by
      filter_upwards [mask_one h 0] with y hy
      rw [hy,one_mul]
      rfl
    have hb : (fun y => mask K 0 y * (T y).2) =ᶠ[𝓝 x] (Prod.snd ∘ T) := by
      filter_upwards [mask_one h 0] with y hy
      rw [hy,one_mul]
      rfl
    have hd := (hT.differentiable (by simp) x).hasFDerivAt
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x hd
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x hd
    rw [diff,diff,ha.fderiv_eq,hb.fderiv_eq,← mul_add]
    erw [h₁.fderiv,h₂.fderiv]
    rfl
  have he : solid z x = 0 := by simp [solid,hx.2 h,origin,norm2,dot]
  rw [he,zero_mul,zero_mul,zero_mul,zero_add]

private theorem wall_upper (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hk : ∀ x, wulff S.c (Rim.axes (Trace.root q) (T x))) {x : Pt}
    (hj : I.Jump x) (he : I.phase x = q) {w : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) :
    w*(T x).1*I.x.d x + w*(T x).2*I.y.d x ≤ G.size x * Trace.price S.c I x := by
  have h := Trace.support_lower (Body.interior_bound hb hs) (hk x)
    (Rim.axes (Trace.root q) (I.normal x))
  have hd : dot (T x) (I.normal x) ≤ Trace.price S.c I x := by
    rw [Trace.price,he]
    apply le_trans _ h
    have hq' := Trace.root_unit q
    unfold unit norm2 dot at hq'
    apply le_of_eq
    simp only [Rim.axes,cross,dot]
    linear_combination -((T x).1*(I.normal x).1+(T x).2*(I.normal x).2) * hq'
  have hw' : w*dot (T x) (I.normal x) ≤ Trace.price S.c I x :=
    (mul_le_mul_of_nonneg_left hd hw.1).trans
      (mul_le_of_le_one_left (Trace.price_pos (Body.interior_bound hb hs) hj).le hw.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left hw' hj.size.le)
  rw [hj.first,hj.second]
  unfold dot
  exact le_of_eq (by ring)

/-- The single-phase test needs no extension to other labels: integrate
the two occupation derivatives against the components of the field. -/
theorem wall_test [IsFiniteMeasure μ] (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hz : Continuum.Field B I) (hq : unit q) (hp : ∀ᵐ x, z x = origin ∨ z x = q)
    (hT : ContDiff ℝ ∞ T) (hk : ∀ x, wulff S.c (Rim.axes (Trace.root q) (T x))) :
    Integrable (fun x => solid z x * divergence T x) ∧
    (∫ x, solid z x * divergence T x) ≤ Trace.outsideCost S.c I := by
  obtain ⟨φ,_,hr,h₁,h₂,he⟩ := wall_tests hz hT
  obtain ⟨_,_,_,hz'⟩ := hz.bounded
  have hi := (bounded_parts hz' hz.integrable).2.2.integrable
  have hx := int_test hi (h₁.partialD e₁)
  have hy := int_test hi (h₂.partialD e₂)
  refine ⟨(hx.add hy).congr he.symm,?_⟩
  have ha := weighted_int I.x.integrable h₁
  have hd := weighted_int I.y.integrable h₂
  rw [integral_congr_ae he,integral_add hx hy,I.x.action _ h₁,I.y.action _ h₂,
    ← integral_add ha hd]
  obtain ⟨hdi,hde⟩ := density_formula hz hb hs 0
  rw [zero_mul,add_zero] at hde
  rw [← hde]
  have hj : ∀ᵐ x ∂G.variation, x ∈ I.rim → I.Jump x ∧ I.phase x = q :=
    (ae_restrict_iff' I.rim_meas).mp (I.jump.and (phase_on_wall I hq hp))
  rw [Gradient.variation,ae_withDensity_iff G.size_measurable.ennreal_ofReal] at hj
  apply integral_mono_ae (ha.add hd) hdi
  filter_upwards [hj,I.inactive,I.size_eq] with x hj hn hx
  simp only [Pi.add_apply,density,charge]
  by_cases h : x ∈ I.rim
  · rw [if_pos h]
    by_cases hs' : G.size x = 0
    · have hm := hx h
      rw [hs',eq_comm,Real.sqrt_eq_zero (by positivity)] at hm
      have h₃ : I.x.d x = 0 := by nlinarith only [hm,sq_nonneg (I.y.d x)]
      have h₄ : I.y.d x = 0 := by nlinarith only [hm,sq_nonneg (I.x.d x)]
      simp [h₃,h₄,hs']
    have h' : 0 < G.size x := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs')
    obtain ⟨hj',hh⟩ := hj (ENNReal.ofReal_pos.mpr h').ne' h
    exact wall_upper hb hs hk hj' hh (hr x)
  simp [h,(hn h).1,(hn h).2]

end PlanarLJ.Cap.Calibration
