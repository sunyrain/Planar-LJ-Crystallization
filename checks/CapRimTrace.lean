import CapRimArea
import CapWindow
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
variable {t s r η b : ℝ} {x : Pt} {Y : Layer}

theorem clip_compare (hs : s ∈ Set.Ico (0:ℝ) 1) : clip t ^ 2 ≤ s ↔ t ≤ √s := by
  have h₀ : 0 ≤ clip t := le_max_left _ _
  have h₁ : √s < 1 := by simpa using Real.sqrt_lt_sqrt hs.1 hs.2
  have h₂ : clip t ^ 2 ≤ s ↔ clip t ≤ √s := (Real.le_sqrt h₀ hs.1).symm
  rw [h₂,clip,max_le_iff,min_le_iff]
  exact ⟨fun h => h.2.resolve_left h₁.not_ge,fun h => ⟨Real.sqrt_nonneg _,Or.inr h⟩⟩

theorem almost_cut : ∀ᵐ s ∂uniformCut, s ∈ Set.Ico (0:ℝ) 1 := by
  have hh : ∀ᵐ s ∂uniformCut, s ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff,measure_singleton])
  filter_upwards [hh,show ∀ᵐ s ∂uniformCut, s ∈ Set.Icc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Icc] with s hs hm
  exact ⟨hm.1,lt_of_le_of_ne hm.2 hs⟩

theorem almost_avoid (X : Config ℝ) (f : Pt → ℝ) :
    ∀ᵐ s ∂uniformCut, ∀ x ∈ X, s ≠ f x := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have h : ∀ᵐ s ∂uniformCut, s ≠ f x :=
      ae_restrict_of_ae (by simp [ae_iff,measure_singleton])
    filter_upwards [h,ih] with s hs hh y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hs
    exact hh y hy

namespace View
variable (V : View)

def threshold (r η : ℝ) (x : Pt) := (2*V.radial x-r)/(r*η)

theorem threshold_compare (hr : 0 < r) (hη : 0 < η) :
    V.threshold r η x ≤ √s ↔ V.radial x ≤ reach r η s := by
  rw [threshold,div_le_iff₀ (mul_pos hr hη),reach]
  constructor <;> intro h <;> linarith only [h]

theorem threshold_exact (hr : 0 < r) (hη : 0 < η) (hx : V.radial x = reach r η s)
    (hs : 0 ≤ s) : s = V.threshold r η x ^ 2 := by
  have h : V.threshold r η x = √s := by
    rw [threshold,div_eq_iff (mul_pos hr hη).ne',hx,reach]
    ring
  rw [h,Real.sq_sqrt hs]

def mask (hr : 0 < r) (hη : 0 < η) : Cut where
  f x := 1-clip (V.threshold r η x)
  L := 4/(r*η)
  nonneg := by positivity
  range x := by
    have ht : 0 ≤ clip (V.threshold r η x) := le_max_left _ _
    have hu : clip (V.threshold r η x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨by linarith only [hu],by linarith only [ht]⟩
  lip x y := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    apply (clip_bound _ _).trans
    rw [threshold,threshold,← sub_div,sub_sub_sub_cancel_right,← mul_sub,
      abs_div,abs_mul,abs_of_pos (mul_pos hr hη),abs_of_pos (by norm_num : (0:ℝ)<2),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [V.radial_lip x y]) (mul_pos hr hη).le

def window (hr : 0 < r) (hη : 0 < η) (hb : 0 ≤ b) : Window :=
  ⟨V.mask hr hη,V.ν,V.normal,r,hr,b,hb⟩

theorem mask_support (hr : 0 < r) (hη : 0 < η) (x : Pt)
    (h : (V.mask hr hη).f x ≠ 0) : V.radial x < (1+η)*r/2 := by
  by_contra! hx
  have hh : 1 ≤ V.threshold r η x :=
    (le_div_iff₀ (mul_pos hr hη)).mpr (by linarith only [hx])
  apply h
  change 1-clip (V.threshold r η x) = 0
  rw [clip,min_eq_left hh,max_eq_right zero_le_one,sub_self]

theorem mask_inner (hr : 0 < r) (hη : 0 < η) (x : Pt)
    (h : V.radial x ≤ r/2) : (V.mask hr hη).f x = 1 := by
  have hh : V.threshold r η x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (mul_pos hr hη).le
  change 1-clip (V.threshold r η x) = 1
  rw [clip,max_eq_left (min_le_of_right_le hh),sub_zero]

theorem radial_place (Y : Layer) (x : Pt) :
    radius V.ν ((V.capture Y).place x) = V.radial (Y.point x)/Y.ε := by
  rw [← V.radial_local,localAt,point_preimage]

theorem cut_square (hr : 0 < r) (hη : 0 < η) (hb : 0 ≤ b)
    (hs : s ∈ Set.Ico (0:ℝ) 1)
    (hn : s ≠ V.threshold r η (Y.point x) ^ 2) :
    Y.point x ∈ nested (V.window hr hη hb) s ↔
      inSquare V.ν (2*reach (r/Y.ε) η s) ((V.capture Y).place x) := by
  change (1-(1-clip (V.threshold r η (Y.point x))))^2 ≤ s ↔ _
  rw [sub_sub_cancel,clip_compare hs,V.threshold_compare hr hη]
  have he : 2*reach (r/Y.ε) η s / 2 = reach r η s / Y.ε := by unfold reach; ring
  constructor
  · intro h
    apply inside_of_radius
    rw [he,V.radial_place]
    exact div_lt_div_of_pos_right (lt_of_le_of_ne h
      (fun e => hn (V.threshold_exact hr hη e hs.1))) Y.pos
  intro h
  have hh := radius_in h
  rw [he,V.radial_place] at hh
  exact (div_le_div_iff_of_pos_right Y.pos).mp hh

theorem cut_ae (hr : 0 < r) (hη : 0 < η) (hb : 0 ≤ b) (Y : Layer) :
    ∀ᵐ s ∂uniformCut, s ∈ Set.Icc (0:ℝ) 1 ∧ ∀ x ∈ Y.X,
      Y.point x ∈ nested (V.window hr hη hb) s ↔
        inSquare V.ν (2*reach (r/Y.ε) η s) ((V.capture Y).place x) := by
  filter_upwards [almost_cut,almost_avoid Y.X (fun x => V.threshold r η (Y.point x) ^ 2)]
    with s hs hh
  exact ⟨⟨hs.1,hs.2.le⟩,fun x hx => V.cut_square hr hη hb hs (hh x hx)⟩

end View
end


section
variable {B : Bulk ℝ} {Y : ℕ → Layer} {Z : ℕ → Pt → Pt} {z : Pt → Pt}
variable {r η b δ A : ℝ} {m : ℕ}

namespace View
variable (V : View)

theorem covered (hb : B.correct) (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (hz : Smooth.Converges Z z) (hi : ∀ᶠ j in atTop, Integrable (Z j))
    (hm : 0 < m) (hr : 0 < r) (hη : 0 < η) (hη' : η ≤ 1) (hδ : 0 < δ) (hc : 0 ≤ b)
    (hw : WindowsMatch B Y Z m V.e δ)
    (hl : 1024*V.loss z r ≤ δ*r*η*A)
    (ht : 10000000000000*((m+1)*A+3*r/(m+1)) ≤ b) :
    Covered hb Y (V.window hr hη hc) := by
  refine ⟨m,10000000,A,η,le_rfl,hη,hη',?_,?_⟩
  · change 1000000*10000000*((m+1)*A+3*r/(m+1)) ≤ b
    linarith only [ht]
  intro d hd
  have hp := pitch_pos m
  filter_upwards [V.area_limit he hz hi hr hη hδ hw hl d hd,
    he.eventually_lt_const (show 0 < r/(10*pitch m) by positivity)] with j hj hε
  refine ⟨V.rects B (Y j) r m,hj,?_⟩
  have hr' : 10*pitch m ≤ r/(Y j).ε := (le_div_iff₀ (Y j).pos).mpr (by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 10*pitch m)).mp hε).le)
  filter_upwards [V.cut_ae hr hη hc (Y j)] with s hs
  exact positions (w := V.window hr hη hc) hb hm hr' hη hη' hs.1 hs.2

theorem choose_depth (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ 60000000000000 ≤ b*((m:ℝ)+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (60000000000000/b)
  refine ⟨m,?_,by linarith only [(div_lt_iff₀ hb).mp hm,hb]⟩
  have hh : 0 < (m:ℝ) := lt_trans (by positivity) hm
  exact_mod_cast hh

/-- Once a depth is fixed, the only smallness requirement on the
square is a bound on the limiting field's half-space trace error. -/
theorem quantitative (hb : B.correct) (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    (hz : Smooth.Converges Z z) (hi : ∀ᶠ j in atTop, Integrable (Z j))
    (hm : 0 < m) (hr : 0 < r) (hη : 0 < η) (hη' : η ≤ 1) (hδ : 0 < δ)
    (hc : 0 < b) (hd : 60000000000000 ≤ b*((m:ℝ)+1))
    (hw : WindowsMatch B Y Z m V.e δ)
    (hl : V.loss z r ≤ (3*δ*η/(1024*((m:ℝ)+1)^2))*r^2) :
    Fits B Y (V.window hr hη (mul_pos hc hr).le) := by
  apply fits_nested hb he hs
  apply tested_of_areas hb
  apply V.covered hb he hz hi hm hr hη hη' hδ _ hw (A := 3*r/((m:ℝ)+1)^2)
  · apply (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1024)).trans
    exact le_of_eq (by field_simp)
  rw [show 10000000000000*(((m:ℝ)+1)*(3*r/((m:ℝ)+1)^2)+3*r/((m:ℝ)+1)) =
      60000000000000*r/((m:ℝ)+1) by field_simp; ring]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [mul_le_mul_of_nonneg_right hd hr.le])

/-- Arbitrarily thin relative collars and arbitrarily small relative
surface errors are allowed. The scale threshold may depend on both. -/
theorem fits (hb : B.correct) (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    (hz : Smooth.Converges Z z) (hi : ∀ᶠ j in atTop, Integrable (Z j))
    (hw : ∀ m : ℕ, 0 < m → ∃ δ : ℝ, 0 < δ ∧ WindowsMatch B Y Z m V.e δ)
    (ht : V.Trace z) (hη : 0 < η) (hη' : η ≤ 1) (hc : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ w : Window, w.r = r ∧ w.ν = V.ν ∧ w.slack = b*r ∧
      (∀ x, w.mask.f x ≠ 0 → V.radial x < (1+η)*r/2) ∧ Fits B Y w := by
  obtain ⟨m,hm,hd⟩ := choose_depth hc
  obtain ⟨δ,hδ,hw⟩ := hw m hm
  filter_upwards [self_mem_nhdsWithin,
    ht (3*δ*η/(1024*((m:ℝ)+1)^2)) (by positivity)] with r hr hl
  change 0 < r at hr
  exact ⟨V.window hr hη (mul_pos hc hr).le,rfl,rfl,rfl,V.mask_support hr hη,
    V.quantitative hb he hs hz hi hm hr hη hη' hδ hc hd hw hl⟩

end View
end


section
variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer}
variable {e η b : ℝ} {z : Pt → Pt}

/-- The actual confined layers satisfy the outer comparison at every
point with a flat trace of the limiting field. -/
theorem View.fits_tags (V : View) (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hz : Smooth.Converges (Smooth.tags h Y) z) (ht : V.Trace z)
    (hη : 0 < η) (hη' : η ≤ 1) (hc : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ w : Window, w.r = r ∧ w.ν = V.ν ∧ w.slack = b*r ∧
      (∀ x, w.mask.f x ≠ 0 → V.radial x < (1+η)*r/2) ∧ Fits B Y w := by
  apply V.fits hb hy.mesh (hy.control.mono (fun _ h => h.2.1)) hz _
    (fun m _ => hy.windows hb hm m V.direction) ht hη hη' hc
  filter_upwards [Smooth.sample_pair hy] with j hj
  exact hj.1.integrable.prodMk hj.2.integrable

end
end PlanarLJ.Cap.Rim
