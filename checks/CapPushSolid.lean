import CapPushCanonical
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

def solid (z : Pt → Pt) (x : Pt) := norm2 (z x)

structure Link (a b h k p q : ℝ) : Prop where
  constant : h = 0 → k ≠ 1 → a = 0 ∧ b = 0
  active : h ≠ 0 → k = 1/2 ∧ p*p + q*q = 1
  factor : k = 1/2 → a = h*p ∧ b = h*q

/-- Both components of the same surface derivative, the phase and
the common weak average of the occupation. -/
structure Interface {μ : Measure Pt} {z : Pt → Pt} (G : Gradient μ z) where
  x : Entry μ e₁ (solid z)
  y : Entry μ e₂ (solid z)
  phase : Pt → Pt
  phase_meas : Measurable phase
  average : Pt → ℝ
  average_meas : Measurable average
  mean : Mean μ (solid z) average
  law : ∀ᵐ t ∂μ,
    Link (G.a.d t) (G.b.d t) (x.d t) (average t) (phase t).1 (phase t).2 ∧
    Link (G.c.d t) (G.d.d t) (y.d t) (average t) (phase t).1 (phase t).2

variable {μ : Measure Pt} {z : Pt → Pt} {K : Set Pt} {C : ℝ} {G : Gradient μ z}
  {f g m n k : Pt → ℝ} {v : Pt}

def Interface.rim (I : Interface G) := {t | I.average t = 1/2}

def Interface.perimeter (I : Interface G) := G.variation.restrict I.rim

def Interface.normal (I : Interface G) (t : Pt) : Pt :=
  (I.x.d t / G.size t,I.y.d t / G.size t)

theorem Interface.rim_meas (I : Interface G) : MeasurableSet I.rim :=
  measurableSet_eq_fun I.average_meas measurable_const

theorem solid_range (H : Profile K C z) : ∀ᵐ x, solid z x = 0 ∨ solid z x = 1 := by
  filter_upwards [H.values] with x hx
  rcases hx.1 with hx|hx
  · exact Or.inl (by simp [solid,hx,norm2,dot,origin])
  exact Or.inr hx

theorem solid_norm (H : Profile K C z) : ∀ᵐ x, solid z x = ‖asComplex (z x)‖ := by
  filter_upwards [solid_range H] with x hx
  have he : ‖asComplex (z x)‖^2 = solid z x := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    rfl
  rcases hx with hx|hx <;> rw [hx] at he ⊢ <;>
    nlinarith only [he,norm_nonneg (asComplex (z x))]

theorem bounded_parts (H : Profile K C z) (hz : Integrable z) :
    Bounded (Prod.fst ∘ z) ∧ Bounded (Prod.snd ∘ z) ∧ Bounded (solid z) := by
  have hb : ∀ᵐ x, |(z x).1| ≤ 1 ∧ |(z x).2| ≤ 1 := by
    filter_upwards [solid_range H] with x hx
    simp only [solid,norm2,dot] at hx
    rcases hx with hx|hx <;> constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  have hf : Bounded (Prod.fst ∘ z) := ⟨hz.fst,hb.mono (fun _ hh => hh.1)⟩
  have hg : Bounded (Prod.snd ∘ z) := ⟨hz.snd,hb.mono (fun _ hh => hh.2)⟩
  refine ⟨hf,hg,((hf.mul hf).integrable.add (hg.mul hg).integrable),?_⟩
  filter_upwards [solid_range H] with x hx
  rcases hx with hx|hx <;> rw [hx] <;> norm_num

theorem Bounded.regular_mean [IsFiniteMeasure μ] (h : Bounded f) :
    ∃ m, Measurable m ∧ Mean μ f m := by
  obtain ⟨u,hu⟩ := h.mean μ
  have ha := hu.square.1
  let g := ha.mk u
  have hg : Measurable g := ha.stronglyMeasurable_mk.measurable
  have he : u =ᵐ[μ] g := ha.ae_eq_mk
  refine ⟨g,hg,hu.square.congr_norm hg.aestronglyMeasurable (he.mono
    (fun _ hx => congrArg norm hx)),fun φ hφ => ?_⟩
  have h₀ : (∫ x, φ x * g x ∂μ) = ∫ x, φ x * u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  rw [h₀]
  exact hu.weak φ hφ

private theorem link {a b h k p q : ℝ} (h₀ : h = a*p+a*p+(b*q+b*q))
    (hk : h*k+h*k = h) (ha : h*p+a*k = a) (hb : h*q+b*k = b) :
    Link a b h k (2*p) (2*q) := by
  have he (ht : k = 1/2) : a = h*(2*p) ∧ b = h*(2*q) := by
    rw [ht] at ha hb
    constructor <;> linarith
  refine ⟨?_,?_,he⟩
  · intro hz hn
    rw [hz,zero_mul,zero_add] at ha hb
    exact ⟨(mul_eq_zero.mp (show a*(k-1)=0 by linarith only [ha])).resolve_right (sub_ne_zero.mpr hn),
      (mul_eq_zero.mp (show b*(k-1)=0 by linarith only [hb])).resolve_right (sub_ne_zero.mpr hn)⟩
  intro hn
  have ht : k = 1/2 := by
    apply mul_left_cancel₀ hn
    linarith only [hk]
  refine ⟨ht,mul_left_cancel₀ hn ?_⟩
  rw [(he ht).1,(he ht).2] at h₀
  linear_combination -h₀

private theorem link_bound {a b h p q i : ℝ} (hl : Link a b h i p q) :
    |h| ≤ |a| + |b| := by
  by_cases hz : h = 0
  · rw [hz,abs_zero]
    exact add_nonneg (abs_nonneg a) (abs_nonneg b)
  obtain ⟨hk,he⟩ := hl.active hz
  rw [(hl.factor hk).1,(hl.factor hk).2,abs_mul,abs_mul,← mul_add]
  apply le_mul_of_one_le_right (abs_nonneg _)
  nlinarith only [he,sq_abs p,sq_abs q,mul_nonneg (abs_nonneg p) (abs_nonneg q),
    abs_nonneg p,abs_nonneg q]

private theorem entries [IsFiniteMeasure μ] (H : Profile K C z) (hz : Integrable z)
    (a : Entry μ v (Prod.fst ∘ z)) (b : Entry μ v (Prod.snd ∘ z))
    (hm : Mean μ (Prod.fst ∘ z) m) (hn : Mean μ (Prod.snd ∘ z) n)
    (hk : Mean μ (solid z) k) (h₁ : Measurable m) (h₂ : Measurable n) :
    ∃ h : Entry μ v (solid z), ∀ᵐ t ∂μ, Link (a.d t) (b.d t) (h.d t) (k t) (2*m t) (2*n t) := by
  obtain ⟨hf,hg,hi⟩ := bounded_parts H hz
  have ha : MemLp a.d 2 μ := a.bounded.mono_exponent le_top
  have hb : MemLp b.d 2 μ := b.bounded.mono_exponent le_top
  let d := fun x => a.d x*m x+a.d x*m x+(b.d x*n x+b.d x*n x)
  have ham := hm.square.mul' (r := 2) a.bounded
  have hbn := hn.square.mul' (r := 2) b.bounded
  have hsq : MemLp d 2 μ := (ham.add ham).add (hbn.add hbn)
  have hd : Carries μ v (solid z) d :=
    (a.action.product a.action hf hf hm hm ha ha).add
      (b.action.product b.action hg hg hn hn hb hb)
      (hf.mul hf).integrable (hg.mul hg).integrable
      ((ham.add ham).integrable (by norm_num)) ((hbn.add hbn).integrable (by norm_num))
  have he := (hd.product hd hi hi hk hk hsq hsq).unique hd
    ((hsq.integrable_mul hk.square).add (hsq.integrable_mul hk.square))
    (hsq.integrable (by norm_num)) (by
      filter_upwards [solid_range H] with x hx
      rcases hx with hx|hx <;> simp [hx])
  have hft := (hd.product a.action hi hf hk hm hsq ha).unique a.action
    ((hsq.integrable_mul hm.square).add (ha.integrable_mul hk.square)) a.integrable (by
      filter_upwards [H.values] with x hx
      rcases hx.1 with h|h
      · simp [h,origin]
      rw [show solid z x = 1 from h,one_mul])
  have hgt := (hd.product b.action hi hg hk hn hsq hb).unique b.action
    ((hsq.integrable_mul hn.square).add (hb.integrable_mul hk.square)) b.integrable (by
      filter_upwards [H.values] with x hx
      rcases hx.1 with h|h
      · simp [h,origin]
      rw [show solid z x = 1 from h,one_mul])
  have hl : ∀ᵐ t ∂μ, Link (a.d t) (b.d t) (d t) (k t) (2*m t) (2*n t) := by
    filter_upwards [he,hft,hgt] with t hh hu hv
    exact link rfl hh hu hv
  have hm' : Measurable d := ((a.measurable.mul h₁).add (a.measurable.mul h₁)).add
    ((b.measurable.mul h₂).add (b.measurable.mul h₂))
  refine ⟨⟨d,hm',?_,hd⟩,hl⟩
  apply (a.bounded.norm.add b.bounded.norm).mono' hm'.aestronglyMeasurable
  filter_upwards [hl] with x hx
  simpa only [Pi.add_apply,Real.norm_eq_abs] using link_bound hx

theorem Gradient.interface [IsFiniteMeasure μ] (G : Gradient μ z)
    (H : Profile K C z) (hz : Integrable z) : Nonempty (Interface G) := by
  obtain ⟨hf,hg,hi⟩ := bounded_parts H hz
  obtain ⟨m,hm,hm'⟩ := hf.regular_mean (μ := μ)
  obtain ⟨n,hn,hn'⟩ := hg.regular_mean (μ := μ)
  obtain ⟨k,hk,hk'⟩ := hi.regular_mean (μ := μ)
  obtain ⟨x,hx⟩ := entries H hz G.a G.b hm' hn' hk' hm hn
  obtain ⟨y,hy⟩ := entries H hz G.c G.d hm' hn' hk' hm hn
  exact ⟨x,y,(fun t => (2*m t,2*n t)),
    (measurable_const.mul hm).prodMk (measurable_const.mul hn),k,hk,hk',hx.and hy⟩

end Chain
end PlanarLJ.Cap.Push
