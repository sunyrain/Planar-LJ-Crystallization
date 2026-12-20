import CapPushProduct
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Smooth
open scoped ContDiff Convolution
namespace Chain

/-- First relation from associativity, second from the equation of the
unit circle together with the origin. -/
structure Relations (a b m n s t r : ℝ) : Prop where
  assoc : (m*n-r)*a + (s-m^2)*b = 0
  circle : (2*m^2+s+t-1)*a + 2*m*n*b = 0

variable {μ : Measure Pt} {v : Pt} {f g A B m n s t r : Pt → ℝ}

theorem Carries.add (ha : Carries μ v f A) (hb : Carries μ v g B)
    (hf : Integrable f) (hg : Integrable g) (hA : Integrable A μ) (hB : Integrable B μ) :
    Carries μ v (fun x => f x + g x) (fun x => A x + B x) := by
  intro φ hφ
  simp only [add_mul,mul_add]
  rw [integral_add (int_test hf (hφ.partialD v)) (int_test hg (hφ.partialD v)),
    ha φ hφ,hb φ hφ]
  have hm := hφ.smooth.continuous
  have hh := hφ.cpt.exists_bound_of_continuous hm
  exact (integral_add (hA.bdd_mul hm.aestronglyMeasurable hh)
    (hB.bdd_mul hm.aestronglyMeasurable hh)).symm

private def coeff (A B m n : Pt → ℝ) := fun x => A x * n x + B x * m x

private theorem coeff_two (ha : MemLp A ⊤ μ) (hb : MemLp B ⊤ μ)
    (hm : Mean μ f m) (hn : Mean μ g n) : MemLp (coeff A B m n) 2 μ :=
  (hn.square.mul' (r := 2) ha).add (hm.square.mul' (r := 2) hb)

private theorem coeff_int (ha : MemLp A 2 μ) (hb : MemLp B 2 μ)
    (hm : Mean μ f m) (hn : Mean μ g n) : Integrable (coeff A B m n) μ :=
  (ha.integrable_mul hn.square).add (hb.integrable_mul hm.square)

/-- The identities use only products of order ≤ 3. In particular
there is no decomposition of the derivative into jump and diffuse
parts and no exceptional set required for traces. -/
theorem relations [IsFiniteMeasure μ] (hf : Bounded f) (hg : Bounded g)
    (hc : ∀ᵐ x, f x*f x*f x + g x*g x*f x = f x)
    (ha : Carries μ v f A) (hb : Carries μ v g B)
    (hA : MemLp A ⊤ μ) (hB : MemLp B ⊤ μ)
    (hm : Mean μ f m) (hn : Mean μ g n) (hs : Mean μ (fun x => f x * f x) s)
    (ht : Mean μ (fun x => g x * g x) t) (hr : Mean μ (fun x => f x * g x) r) :
    ∀ᵐ x ∂μ, Relations (A x) (B x) (m x) (n x) (s x) (t x) (r x) := by
  have h₁ : MemLp A 2 μ := hA.mono_exponent le_top
  have h₂ : MemLp B 2 μ := hB.mono_exponent le_top
  have hff : Carries μ v (fun x => f x * f x) (coeff A A m m) :=
    ha.product ha hf hf hm hm h₁ h₁
  have hfg : Carries μ v (fun x => f x * g x) (coeff A B m n) :=
    ha.product hb hf hg hm hn h₁ h₂
  have hgg : Carries μ v (fun x => g x * g x) (coeff B B n n) :=
    hb.product hb hg hg hn hn h₂ h₂
  have hs' := coeff_two hA hA hm hm
  have ht' := coeff_two hB hB hn hn
  have hr' := coeff_two hA hB hm hn
  have he := (hff.product hb (hf.mul hf) hg hs hn hs' h₂).unique
    (ha.product hfg hf (hf.mul hg) hm hr h₁ hr')
    (coeff_int hs' h₂ hs hn) (coeff_int h₁ hr' hm hr)
    (Eventually.of_forall fun _ => mul_assoc _ _ _)
  have hu := (hff.product ha (hf.mul hf) hf hs hm hs' h₁).add
    (hgg.product ha (hg.mul hg) hf ht hm ht' h₁)
    (((hf.mul hf).mul hf).integrable) (((hg.mul hg).mul hf).integrable)
    (coeff_int hs' h₁ hs hm) (coeff_int ht' h₁ ht hm)
  have hv := hu.unique ha ((coeff_int hs' h₁ hs hm).add (coeff_int ht' h₁ ht hm))
    (h₁.integrable (by norm_num)) hc
  filter_upwards [he,hv] with x hx hy
  simp only [coeff] at hx hy
  constructor
  · linear_combination hx
  · linear_combination hy

private theorem cancel {a b c d u v : ℝ} (hd : a*d - b*c ≠ 0)
    (h₁ : u*a + v*b = 0) (h₂ : u*c + v*d = 0) : u = 0 ∧ v = 0 := by
  constructor
  · exact (mul_eq_zero.mp (show u*(a*d-b*c) = 0 by linear_combination d*h₁-b*h₂)).resolve_right hd
  exact (mul_eq_zero.mp (show v*(a*d-b*c) = 0 by linear_combination a*h₂-c*h₁)).resolve_right hd

private theorem determinant {a b c d u w p q l : ℝ}
    (h₁ : Relations a b u w p q l) (h₂ : Relations c d u w p q l)
    (h₃ : Relations b a w u q p l) (h₄ : Relations d c w u q p l) : a*d-b*c = 0 := by
  by_contra hd
  have he : b*c-a*d ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hd
  have hp := (cancel hd h₁.assoc h₂.assoc).2
  have hq := (cancel he h₃.assoc h₄.assoc).2
  obtain ⟨hx,hu⟩ := cancel hd h₁.circle h₂.circle
  have hy := (cancel he h₃.circle h₄.circle).1
  rcases mul_eq_zero.mp hu with h|h
  · have hz : u = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [hz] at hx hp
    linarith only [hx,hy,hp,hq]
  rw [h] at hy hq
  linarith only [hx,hy,hp,hq]

/-- Rank one of the full distributional derivative for maps valued in
the unit circle together with zero. This works for *every* pair of
directions. No BV chain rule or rectifiability theorem is used. -/
theorem rank_one [IsFiniteMeasure μ] {v w : Pt} {C D : Pt → ℝ}
    (hf : Bounded f) (hg : Bounded g)
    (hc : ∀ᵐ x, (f x = 0 ∧ g x = 0) ∨ f x^2 + g x^2 = 1)
    (ha : Carries μ v f A) (hb : Carries μ v g B)
    (hh : Carries μ w f C) (hd : Carries μ w g D)
    (hA : MemLp A ⊤ μ) (hB : MemLp B ⊤ μ) (hC : MemLp C ⊤ μ) (hD : MemLp D ⊤ μ) :
    ∀ᵐ x ∂μ, A x * D x - B x * C x = 0 := by
  obtain ⟨m,hm⟩ := hf.mean μ
  obtain ⟨n,hn⟩ := hg.mean μ
  obtain ⟨s,hs⟩ := (hf.mul hf).mean μ
  obtain ⟨t,ht⟩ := (hg.mul hg).mean μ
  obtain ⟨r,hr⟩ := (hf.mul hg).mean μ
  have hr' : Mean μ (fun x => g x * f x) r := by simpa only [mul_comm (g _) (f _)] using hr
  have h₁ : ∀ᵐ x, f x*f x*f x + g x*g x*f x = f x := by
    filter_upwards [hc] with x hx
    rcases hx with hx|hx
    · simp [hx.1]
    linear_combination f x * hx
  have h₂ : ∀ᵐ x, g x*g x*g x + f x*f x*g x = g x := by
    filter_upwards [hc] with x hx
    rcases hx with hx|hx
    · simp [hx.2]
    linear_combination g x * hx
  filter_upwards [relations hf hg h₁ ha hb hA hB hm hn hs ht hr,
    relations hf hg h₁ hh hd hC hD hm hn hs ht hr,
    relations hg hf h₂ hb ha hB hA hn hm ht hs hr',
    relations hg hf h₂ hd hh hD hC hn hm ht hs hr'] with x hu hv hw hy
  exact determinant hu hv hw hy

end Chain
end PlanarLJ.Cap.Push
