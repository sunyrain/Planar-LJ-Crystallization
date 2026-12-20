import CapRimBuild
import CapThreshold

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical

/-- Rectangular covers may overlap. Half-widths include any buffer
required by the matching test. -/
structure Rect where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  ha : 1 ≤ a
  hb : 1 ≤ b

def Rect.covers (ν : Pt) (D : Rect) (p : Pt) := |dot p ν-D.x| ≤ D.a ∧ |cross ν p-D.y| ≤ D.b

def Rect.count (D : Rect) := 144*D.a*D.b

theorem rectangle_cover {ν : Pt} (hu : unit ν) {p : Pt → Prop} {r : ℝ}
    (L : List Rect) (h : ∀ x, p x → ∃ D ∈ L, Rect.covers ν D x)
    (ha : (L.map Rect.count).sum ≤ r) : Bound p r := by
  have hh : Bound (fun x => ∃ D ∈ L, Rect.covers ν D x) (L.map Rect.count).sum := by
    clear h ha
    induction L with
    | nil =>
      intro X _ hX
      cases X with
      | nil => simp
      | cons x _ => simpa using hX x List.mem_cons_self
    | cons D L ih =>
      rw [List.map_cons,List.sum_cons]
      apply ((box_bound (frame hu) D.x D.y D.ha D.hb).join ih).sub le_rfl
      rintro x ⟨A,hA,hx⟩
      rcases List.mem_cons.mp hA with rfl|hA
      · exact Or.inl hx
      · exact Or.inr ⟨A,hA,hx⟩
  exact hh.sub ha h

variable {B : Bulk ℝ} {Y : Layer} {E : Set Pt} {ν x : Pt} {R b K : ℝ}
variable {m n : ℕ} {G : Gauge ν R m}
variable {I : Fin n → Finset Pt} {v : Fin n → Pt}

namespace Pieces

variable (D : Pieces B Y E G I v) (hb : B.correct) (hv : ∀ i, norm2 (v i) ≤ 4)

/-- Only shallow failures are counted. There is no loss attributed
to the central rows, even when they belong to an end rectangle. -/
def failed (x : Pt) :=
  G.shallow x ∧
  ((∃ y ∈ old Y E, D.A.place y = x ∧ ¬(D.fill hb hv).Unchanged y) ∨
   ((D.fill hb hv).Has x ∧ x ∉ (D.fill hb hv).kept ∧ x ∉ D.central ∧ ¬(D.fill hb hv).Flat x))

theorem exceptions (hs : Loose Y.X) {r : ℝ} (hf : Bound (D.failed hb hv) r) :
    ∃ bad : Finset Pt, D.Tests hb hv bad ∧ (bad.card:ℝ) ≤ r := by
  obtain ⟨C,hc,hw⟩ := (D.fill hb hv).make hb hs
  let bad := C.X.toFinset.filter (D.failed hb hv)
  have hh (x : Pt) (hx : D.failed hb hv x) : x ∈ bad := by
    have h : (D.fill hb hv).Has x := by
      rcases hx.2 with ⟨y,hy,rfl,_⟩|h
      · exact Or.inl (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
      · exact h.1
    have hi : inSquare ν C.l x := by
      apply inside_of_radius
      have ho := hx.1.2
      rw [hc,Gauge.side]
      unfold Gauge.far at ho
      linarith only [ho,G.wide,thick_lower m,G.large,Nat.cast_nonneg (α:=ℝ) m]
    exact Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (((hw x).mpr h).resolve_right (fun e => e.2 hi)),hx⟩
  refine ⟨bad,⟨?_,?_⟩,hf.use (cellSep C.ok) (fun _ _ h => h)⟩
  · intro x hx hw hn
    by_contra h
    exact hn (hh _ ⟨hw,Or.inl ⟨x,hx,rfl,h⟩⟩)
  · intro x hx hk hc hw hn
    by_contra h
    exact hn (hh _ ⟨hw,Or.inr ⟨hx,hk,hc,h⟩⟩)

end Pieces

end

section
variable {R η a b : ℝ}

/-- Half-side R(1+η√s)/2 with the parameter s uniform on [0,1]. -/
def reach (R η s : ℝ) := R*(1+η*√s)/2

def level (R η x : ℝ) := clip ((2*x-R)/(R*η))

def hit (R η x a : ℝ) := Set.Icc ((level R η (|x|-a))^2) ((level R η (|x|+a))^2)

theorem level_range (R η x : ℝ) : level R η x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem reaches (hR : 0 < R) (hη : 0 < η) {x s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : abs (reach R η s - |x|) ≤ a) : s ∈ hit R η x a := by
  have hp := Real.sqrt_nonneg s
  have hq : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  unfold reach at hl hr
  have hl' : level R η (|x|-a) ≤ √s :=
    max_le hp (min_le_of_right_le ((div_le_iff₀ (mul_pos hR hη)).mpr (by linarith)))
  have hr' : √s ≤ level R η (|x|+a) :=
    le_max_of_le_right (le_min hq ((le_div_iff₀ (mul_pos hR hη)).mpr (by linarith)))
  exact ⟨(pow_le_pow_left₀ (level_range _ _ _).1 hl' 2).trans_eq (Real.sq_sqrt hs.1),
    (Real.sq_sqrt hs.1).symm.trans_le (pow_le_pow_left₀ hp hr' 2)⟩

theorem hit_measure (hR : 0 < R) (hη : 0 < η) (x : ℝ) (ha : 0 ≤ a) :
    uniformCut.real (hit R η x a) ≤ 8*a/(R*η) := by
  let l := level R η (|x|-a)
  let u := level R η (|x|+a)
  have hl := level_range R η (|x|-a)
  have hu := level_range R η (|x|+a)
  have h : |u-l| ≤ 4*a/(R*η) := by
    unfold u l level
    apply (clip_bound _ _).trans
    rw [← sub_div,show 2*(|x|+a)-R-(2*(|x|-a)-R) = 4*a by ring,abs_of_nonneg (by positivity)]
  have hu' : u^2-l^2 ≤ 8*a/(R*η) := by
    change l ∈ Set.Icc (0:ℝ) 1 at hl
    change u ∈ Set.Icc (0:ℝ) 1 at hu
    have he := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h)
      (show 0 ≤ u+l by linarith [hu.1,hl.1])
    have hf := mul_le_mul_of_nonneg_left (show u+l ≤ 2 by linarith [hu.2,hl.2])
      (show 0 ≤ 4*a/(R*η) by positivity)
    simp only [div_eq_mul_inv] at he hf ⊢
    linarith only [he,hf]
  have hh : uniformCut.real (hit R η x a) ≤ volume.real (Set.Icc (l^2) (u^2)) := by
    rw [uniformCut,hit,measureReal_restrict_apply measurableSet_Icc]
    exact measureReal_mono Set.inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  apply hh.trans
  rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal']
  exact max_le hu' (by positivity)

def sideCharge (R η x a b : ℝ) := (hit R η x a).indicator (fun _ => 4*b)

theorem side_mean (hR : 0 < R) (hη : 0 < η) (x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (sideCharge R η x a b) uniformCut ∧
    R*η*(∫ s, sideCharge R η x a b s ∂uniformCut) ≤ 32*a*b := by
  have hm : MeasurableSet (hit R η x a) := measurableSet_Icc
  refine ⟨(integrable_const _).indicator hm,?_⟩
  rw [sideCharge,integral_indicator_const _ hm,smul_eq_mul]
  have h := (le_div_iff₀ (mul_pos hR hη)).mp (hit_measure hR hη x ha)
  linarith only [mul_le_mul_of_nonneg_right h hb]

def swept (R η : ℝ) (L : List Rect) (s : ℝ) :=
  vsum L fun D => sideCharge R η D.x D.a D.b s + sideCharge R η D.y D.b D.a s

def areaCost (L : List Rect) := vsum L fun D => (64:ℝ)*D.a*D.b

theorem swept_positive (R η : ℝ) (L : List Rect) (s : ℝ) : 0 ≤ swept R η L s := by
  have hh (x a b : ℝ) (h : 1 ≤ b) : 0 ≤ sideCharge R η x a b s := by
    rw [sideCharge,Set.indicator]
    split <;> linarith
  unfold swept
  rw [← sum_zero L]
  exact sumCompare _ _ _ (fun D _ => add_nonneg (hh _ _ _ D.hb) (hh _ _ _ D.ha))

theorem sweep_bound (hR : 0 < R) (hη : 0 < η) (L : List Rect) :
    Integrable (swept R η L) uniformCut ∧
    R*η*(∫ s, swept R η L s ∂uniformCut) ≤ areaCost L := by
  induction L with
  | nil => exact ⟨integrable_const (0:ℝ),by simp [swept,vsum,areaCost]⟩
  | cons D L ih =>
    have ha : 0 ≤ D.a := by linarith [D.ha]
    have hb : 0 ≤ D.b := by linarith [D.hb]
    obtain ⟨hi,h₁⟩ := side_mean hR hη D.x ha hb
    obtain ⟨hj,h₂⟩ := side_mean hR hη D.y hb ha
    refine ⟨(hi.add hj).add ih.1,?_⟩
    have hh := integral_add' (hi.add hj) ih.1
    simp only [Pi.add_apply] at hh
    rw [integral_add hi hj] at hh
    change (∫ s, swept R η (D::L) s ∂uniformCut) = _ at hh
    rw [hh]
    change _ ≤ 64*D.a*D.b+areaCost L
    linarith only [h₁,h₂,ih.2]

end

section
variable {B : Bulk ℝ} {Y : ℕ → Layer} {Z : Layer} {E : Set Pt} {w : Window}
variable {m : ℕ} {b K A : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℝ → Set Pt}

/-- Finite geometric input to the replacement. Only the sites at the
two rims of the transition and the exceptional positions are tested.
The amount charged to the exceptional set can be verified by
`rectangle_cover` without enumerating its points. -/
def Positions (hb : B.correct) (Z : Layer) (w : Window) (E : Set Pt)
    (m : ℕ) (K b : ℝ) :=
  ∃ G : Gauge w.ν (w.r/Z.ε) m, ∃ n, ∃ I : Fin n → Finset Pt, ∃ τ : Fin n → Pt,
    ∀ v : Fin n → Pt, ∀ hv : ∀ i, Represents B.b (τ i) (v i),
    ∃ D : Pieces B Z E G I v, Bound (D.failed hb (fun i => (hv i).2))
      (K*((m+1)*b+((m:ℝ)+1)^4+(w.r/Z.ε)/(m+1)))

theorem splice_of_positions (hb : B.correct) (hs : Loose Z.X) (hk : 10000000 ≤ K)
    (h : Positions hb Z w E m K b) :
    Splice B Z E w (profile m (by linarith : 0 < K) (div_pos w.pos Z.pos) b) := by
  obtain ⟨G,n,I,τ,h⟩ := h
  refine ⟨n,panels G I τ,?_⟩
  intro v hv
  obtain ⟨D,hD⟩ := h v hv
  have ht : ∀ i, norm2 (v i) ≤ 4 := fun i => (hv i).2
  obtain ⟨bad,he,hc⟩ := D.exceptions hb ht hs hD
  obtain ⟨C,J,hl,hh⟩ := D.build hb ht hs he (by linarith : 0 < K) hk (b:=b) hc τ
  refine ⟨C,J,?_,hh⟩
  rw [hl,mul_comm,← div_le_iff₀ Z.pos]
  unfold Gauge.side
  linarith only [G.low,G.large]

/-- The local cell estimate in microscopic coordinates, for the actual
chosen set of original sites and all interactions with the exterior. -/
theorem square_replacement (hb : B.correct) (hs : Loose Z.X) (hk : 10000000 ≤ K)
    (hb' : 0 ≤ b) (h : Positions hb Z w E m K b) :
    ∃ p : Patch B w.ν, w.r/Z.ε ≤ p.l ∧ p.q ≤
      (∑ x ∈ old Z E, rowDelta B Z.X x) +
      1000000*K*(((m:ℝ)+1)*b+((m:ℝ)+1)^4+3*(w.r/Z.ε)/(m+1)+√(w.r/Z.ε)) := by
  obtain ⟨n,P,hg⟩ := splice_of_positions hb hs hk h
  choose v hv using fun i => representative hb (P i).shift ((P i).force B)
  obtain ⟨C,J,hl,hc⟩ := hg v (fun i => (hv i).1)
  obtain ⟨p,he,hp⟩ := J.patch hb w.normal (fun i => (hv i).2)
  have hK : 0 < K := by linarith
  have hc' := (profile m hK (div_pos w.pos Z.pos) b).total hc
  refine ⟨p,(div_le_iff₀ Z.pos).mpr (by rwa [he,mul_comm]),?_⟩
  exact hp.trans (add_le_add le_rfl (hc'.trans (profile_cost m hK (div_pos w.pos Z.pos) hb')))

/-- Scalar data of a usable square family. The only integral input is
the mean failed length in rescaled units, with an arbitrarily small
error. No fit in energy or preselected limiting cell is assumed. -/
def Tested (hb : B.correct) (Y : ℕ → Layer) (w : Window) (μ : Measure ℝ)
    (U : ℝ → Set Pt) :=
  ∃ m : ℕ, ∃ K A : ℝ, 10000000 ≤ K ∧
    1000000*K*((m+1)*A+3*w.r/(m+1)) ≤ w.slack ∧
    ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ b : ℝ → ℝ,
      Integrable b μ ∧ (Y j).ε * (∫ s, b s ∂μ) ≤ A+d ∧
      ∀ᵐ s ∂μ, 0 ≤ b s ∧ Positions hb (Y j) w (U s) m K (b s)

theorem fits_of_positions (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    (hm : ∀ x, MeasurableSet {s | x ∈ U s})
    (hw : ∀ x, μ.real {s | x ∈ U s} = w.weight x)
    (ht : Tested hb Y w μ U) : Fits B Y w := by
  obtain ⟨m,K,A,hk,hslack,ht⟩ := ht
  refine fits_of_profiles hb he hm hw (hK:=(by linarith : 0 < K)) ?_ hslack
  intro d hd
  filter_upwards [ht d hd,hs] with j hj hs
  obtain ⟨b,hi,hc,h⟩ := hj
  refine ⟨b,hi,hc,?_⟩
  filter_upwards [h] with s hs'
  exact ⟨hs'.1,splice_of_positions hb hs hk hs'.2⟩

theorem fits_nested (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    (ht : Tested hb Y w uniformCut (nested w)) : Fits B Y w :=
  fits_of_positions hb he hs (fun _ => measurableSet_Ici) (nested_weight w) ht

theorem boundary_of_positions (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    {D : Set Pt} {c : Pt → ℝ} {P : ℝ}
    (h : ∀ A ⊆ D, IsCompact A → ∀ δ : ℝ, 0 < δ →
      ∃ n, ∃ w : Fin n → Window, Apart w ∧
        (∀ i, Tested hb Y (w i) uniformCut (nested (w i))) ∧
        (∀ i, ∀ x ∈ A, (w i).mask.f x = 0) ∧
        P ≤ (∑ i, ((w i).r * c (w i).ν - (w i).slack)) + δ) :
    Boundary B c Y D P := by
  intro A ha hc δ hd
  obtain ⟨n,w,ho,ht,hw,hp⟩ := h A ha hc δ hd
  exact ⟨n,w,ho,fun i => fits_nested hb he hs (ht i),hw,hp⟩

/-- Rectangles covering the failed windows are specified before the
cut. Their total area controls the mean failed length even when some
rectangles overlap. The last condition only tests finite positions. -/
def Covered (hb : B.correct) (Y : ℕ → Layer) (w : Window) :=
  ∃ m : ℕ, ∃ K A η : ℝ, 10000000 ≤ K ∧ 0 < η ∧ η ≤ 1 ∧
    1000000*K*((m+1)*A+3*w.r/(m+1)) ≤ w.slack ∧
    ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ L : List Rect,
      (Y j).ε^2 * areaCost L ≤ w.r*η*(A+d) ∧
      ∀ᵐ s ∂uniformCut, Positions hb (Y j) w (nested w s) m K (swept (w.r/(Y j).ε) η L s)

theorem tested_of_areas (hb : B.correct) (h : Covered hb Y w) :
    Tested hb Y w uniformCut (nested w) := by
  obtain ⟨m,K,A,η,hk,hη,_,ha,ht⟩ := h
  refine ⟨m,K,A,hk,ha,?_⟩
  intro d hd
  filter_upwards [ht d hd] with j hj
  obtain ⟨L,hL,hp⟩ := hj
  obtain ⟨hi,hm⟩ := sweep_bound (div_pos w.pos (Y j).pos) hη L
  refine ⟨_,hi,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (mul_pos w.pos hη)
    apply le_trans _ hL
    apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
    exact le_of_eq (by have := (Y j).pos; field_simp)
  · filter_upwards [hp] with s hs'
    exact ⟨swept_positive _ _ _ _,hs'⟩

theorem boundary_of_areas (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) (hs : ∀ᶠ j in atTop, Loose (Y j).X)
    {D : Set Pt} {c : Pt → ℝ} {P : ℝ}
    (h : ∀ A ⊆ D, IsCompact A → ∀ δ : ℝ, 0 < δ →
      ∃ n, ∃ w : Fin n → Window, Apart w ∧ (∀ i, Covered hb Y (w i)) ∧
        (∀ i, ∀ x ∈ A, (w i).mask.f x = 0) ∧
        P ≤ (∑ i, ((w i).r * c (w i).ν - (w i).slack)) + δ) :
    Boundary B c Y D P := by
  apply boundary_of_positions hb he hs
  intro A ha hc δ hd
  obtain ⟨n,w,ho,ht,hw,hp⟩ := h A ha hc δ hd
  exact ⟨n,w,ho,fun i => tested_of_areas hb (ht i),hw,hp⟩

end

end PlanarLJ.Cap.Rim
