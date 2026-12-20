import CapStokesError
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Smooth

namespace Stokes

open Push

variable {X : Config ℝ} {M : Mesh} {B : Bulk ℝ} {J : KernelData B}
  {f g : Pt → ℝ} {R : ℝ}

def directional (X : Config ℝ) (N : ℕ) (p v : Pt) (f : Pt → ℝ) :=
  ∑ t ∈ triples X, ((∫ x in cell N p t, diff v f x : ℝ):ℂ) *
    Push.asComplex (sixth (csub t.2.1 t.1))

private theorem reconstruct (X : Config ℝ) (N : ℕ) (p : Pt) (f : Pt → ℝ) {A : ℝ}
    (h : ∀ minus, ‖∑ t ∈ triples X, modeled minus N p f t‖ ≤ A) :
    ‖directional X N p e₁ f‖ ≤ A ∧ ‖directional X N p e₂ f‖ ≤ A := by
  let m (s : Bool) := ∑ t ∈ triples X, modeled s N p f t
  have h₁ : m false - m true = 2 * Complex.I * directional X N p e₁ f := by
    rw [directional,Finset.mul_sum]
    unfold m
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [modeled,moment,Flux.modelForm,if_true,Bool.false_eq_true,if_false]
    ring
  have h₂ : m false + m true = -(2:ℂ) * directional X N p e₂ f := by
    rw [directional,Finset.mul_sum]
    unfold m
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    simp only [modeled,moment,Flux.modelForm,if_true,Bool.false_eq_true,if_false]
    ring
  have he := (norm_sub_le (m false) (m true)).trans (add_le_add (h false) (h true))
  have he' := (norm_add_le (m false) (m true)).trans (add_le_add (h false) (h true))
  rw [h₁,norm_mul,norm_mul,Complex.norm_two,Complex.norm_I] at he
  rw [h₂,norm_mul,norm_neg,Complex.norm_two] at he'
  constructor <;> linarith only [he,he']

private theorem projection (hw : Wide X) (N : ℕ) (p : Pt) (hf : Test f) (hg : Test g) :
    let v := directional X N p e₁ f + directional X N p e₂ g
    (∫ x, (label Real.sqrt N p X x).1 * divergence f g x) = v.re ∧
    (∫ x, (label Real.sqrt N p X x).2 * divergence f g x) = v.im := by
  have hi : Integrable (divergence f g) := ((hf.partialD e₁).plus (hg.partialD e₂)).integrable
  rw [label_integral hw N p hi Prod.fst rfl,label_integral hw N p hi Prod.snd rfl]
  have he (t : Triple) : (∫ x in cell N p t, divergence f g x) =
      (∫ x in cell N p t, diff e₁ f x) + ∫ x in cell N p t, diff e₂ g x :=
    integral_add (hf.partialD _).integrable.integrableOn (hg.partialD _).integrable.integrableOn
  unfold cell at he
  simp only [directional,cell,Complex.add_re,Complex.add_im,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Push.asComplex,← Finset.sum_add_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro t _ <;> rw [he t] <;> ring

private theorem density_integrable (hf : Test f) (hg : Test g) :
    Integrable (density f g) := by
  have h {u : Pt → ℝ} (hu : Test u) (v : Pt) : Integrable (fun x => diff v u x^2) := by
    simp only [sq]
    exact (hu.partialD v).pair (hu.partialD v)
  exact (((h hf e₁).add (h hf e₂)).add (h hg e₁)).add (h hg e₂)

private theorem dual_bound (H : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hb : B.correct) (hm : Margin J) (N : ℕ) (p : Pt)
    (hf : Test f) (hg : Test g) (hu : ∀ x, |f x| + |g x| ≤ R) :
    let A := 2400 * (scaleN N * delta B X) * R +
      180 * √(scaleN N ^ 2 * delta B X) * √(∫ x, density f g x)
    |∫ x, (label Real.sqrt N p X x).1 * divergence f g x| ≤ A ∧
    |∫ x, (label Real.sqrt N p X x).2 * divergence f g x| ≤ A := by
  have hd := density_integrable hf hg
  have h (x : Pt) : (diff e₁ f x ^ 2 ≤ density f g x ∧ diff e₂ f x ^ 2 ≤ density f g x) ∧
      (diff e₁ g x ^ 2 ≤ density f g x ∧ diff e₂ g x ^ 2 ≤ density f g x) := by
    unfold density
    constructor <;> constructor <;> linarith only [sq_nonneg (diff e₁ f x),
      sq_nonneg (diff e₂ f x),sq_nonneg (diff e₁ g x),sq_nonneg (diff e₂ g x)]
  have h₁ := reconstruct X N p f (fun minus => modeled_bound H hp hn hs hb hm hf
    (fun x => (le_add_of_nonneg_right (abs_nonneg _)).trans (hu x)) hd
    (fun x => (h x).1) minus N p)
  have h₂ := reconstruct X N p g (fun minus => modeled_bound H hp hn hs hb hm hg
    (fun x => (le_add_of_nonneg_left (abs_nonneg _)).trans (hu x)) hd
    (fun x => (h x).2) minus N p)
  have ha := (norm_add_le _ _).trans (add_le_add h₁.1 h₂.2)
  obtain ⟨hr,hi⟩ := projection (loose_wide hs) N p hf hg
  dsimp only
  rw [hr,hi]
  constructor
  · exact ((Complex.abs_re_le_norm _).trans ha).trans_eq (by ring)
  exact ((Complex.abs_im_le_norm _).trans ha).trans_eq (by ring)

/-- A uniform weak estimate for the two coordinates of the original
orientation label at a single scale, for arbitrary translations. -/
theorem weak (H : M.Valid X) (hp : M.Pointed X) (hn : X.Nodup)
    (hs : Loose X) (hb : B.correct) (hm : Margin J) (N : ℕ) (p : Pt) :
    let C := 2400 * (scaleN N * delta B X)
    let η := 180 * √(scaleN N ^ 2 * delta B X)
    Weak (Prod.fst ∘ label Real.sqrt N p X) C η ∧
    Weak (Prod.snd ∘ label Real.sqrt N p X) C η := by
  have hd : 0 ≤ delta B X :=
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => strain_nonneg _)).trans
      (strain_cost H hp hn hs hb hm)
  have hε := scaleN_nonneg N
  exact ⟨⟨by positivity,by positivity,
    fun _ _ hf hg _ hu => (dual_bound H hp hn hs hb hm N p hf hg hu).1⟩,
    ⟨by positivity,by positivity,
    fun _ _ hf hg _ hu => (dual_bound H hp hn hs hb hm N p hf hg hu).2⟩⟩

end Stokes

end PlanarLJ.Cap
