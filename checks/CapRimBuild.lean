import CapRimCell

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
variable {R : ℝ} {m : ℕ} {ν x y p v : Pt}

theorem thick_pos (m : ℕ) : 0 < thickness m := by unfold thickness; positivity

theorem small_accuracy (m : ℕ) : accuracy m ≤ 1/16 := by
  have h₀ : 2 ≤ thickness m := by linarith only [thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  have h : 0 ≤ 1/(thickness m)^2 := by positivity
  have hh : 1/(thickness m)^2 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  unfold accuracy
  nlinarith

def clip (t : ℝ) := max 0 (min 1 t)

theorem clip_bound (s t : ℝ) : |clip s-clip t| ≤ |s-t| := by
  have hl (s t : ℝ) : clip s-clip t ≤ |s-t| := by
    unfold clip
    obtain ⟨ha,hb⟩ := abs_le.mp (le_refl |s-t|)
    rcases min_choice (1:ℝ) s with hs|hs <;> rcases min_choice (1:ℝ) t with ht|ht <;>
      rw [hs,ht] <;> simp only [sub_le_iff_le_add,max_le_iff] <;>
      constructor <;> linarith [abs_nonneg (s-t),le_min_iff.mp hs.ge,le_min_iff.mp ht.ge,
        le_max_left (0:ℝ) 1,le_max_right (0:ℝ) 1,le_max_left (0:ℝ) t,le_max_right (0:ℝ) t]
  exact abs_le.mpr ⟨by linarith only [hl t s,abs_sub_comm t s],hl s t⟩

namespace Gauge

variable (G : Gauge ν R m)

def ramp (p : Pt) := clip (2-3*(radius ν p-G.a)/thickness m)

theorem range (p : Pt) : G.ramp p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem slow : Slow m G.ramp := by
  intro p q
  have hpq : 0 ≤ d2 p q := norm_pos _
  have hh : d2 p q ≤ √(d2 p q)*√(d2 p q) := (Real.mul_self_sqrt hpq).ge
  have hl := radius_step G.unit (Real.sqrt_nonneg _) hh
  have hr := radius_step G.unit (Real.sqrt_nonneg _) (x:=q) (y:=p) (by rwa [distSymm])
  have he : (radius ν p-radius ν q)^2 ≤ d2 p q := by
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (show |radius ν p-radius ν q| ≤ √(d2 p q) by rw [abs_le]; constructor <;> linarith) 2
    rwa [sq_abs,Real.sq_sqrt hpq] at h
  unfold ramp
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (clip_bound (2-3*(radius ν p-G.a)/thickness m) (2-3*(radius ν q-G.a)/thickness m)) 2
  rw [sq_abs,sq_abs] at h
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  have ht := thick_pos m
  rw [← mul_pow,show (2-3*(radius ν p-G.a)/thickness m -
      (2-3*(radius ν q-G.a)/thickness m))*thickness m = -3*(radius ν p-radius ν q)
      by field_simp; ring,mul_pow]
  linarith only [he]

theorem ramp_move (hv : norm2 v ≤ 4) (h : d2 y (plusP p v) ≤ accuracy m) :
    d2 (blend G.ramp p y) p ≤ 3*3 := by
  have hu := G.range p
  have hd := Window.triangleSq y (plusP p v) p
  rw [distSymm (plusP p v),plusDist] at hd
  have hh : (G.ramp p)^2 ≤ 1 := by nlinarith only [hu.1,hu.2]
  rw [show d2 (blend G.ramp p y) p = (G.ramp p)^2*d2 y p by
    simp only [blend,d2,csub,plusP,scale,norm2,dot]; ring]
  exact (mul_le_of_le_one_left (show 0 ≤ d2 y p from norm_pos _) hh).trans
    (by linarith only [h,hd,hv,small_accuracy m])

theorem lower_plateau (hv : norm2 v ≤ 4) (h : d2 y (plusP p v) ≤ accuracy m)
    (hl : radius ν (blend G.ramp p y) ≤ G.a+1) : blend G.ramp p y = y := by
  have hs := G.ramp_move hv h
  rw [distSymm] at hs
  have hr := radius_step G.unit (by norm_num) hs
  have he : G.ramp p = 1 := by
    rw [ramp,clip,min_eq_left _,max_eq_right zero_le_one]
    rw [le_sub_comm,div_le_iff₀ (thick_pos m)]
    unfold thickness
    linarith only [hr,hl,Nat.cast_nonneg (α:=ℝ) m]
  ext <;> simp [blend,he,plusP,scale,csub]

theorem upper_plateau (hv : norm2 v ≤ 4) (h : d2 y (plusP p v) ≤ accuracy m)
    (hl : G.a + thickness m - 1 ≤ radius ν (blend G.ramp p y)) : blend G.ramp p y = p := by
  have hr := radius_step G.unit (by norm_num) (G.ramp_move hv h)
  have he : G.ramp p = 0 := by
    rw [ramp,clip,max_eq_left (le_trans (min_le_right _ _) _)]
    rw [sub_nonpos,le_div_iff₀ (thick_pos m)]
    unfold thickness at hl ⊢
    linarith only [hr,hl,Nat.cast_nonneg (α:=ℝ) m]
  ext <;> simp [blend,he,plusP,scale,csub]

end Gauge

end

section
open Classical

variable {B : Bulk ℝ} {Y : Layer} {E : Set Pt} {ν p q x : Pt} {R : ℝ}
variable {m n : ℕ} {G : Gauge ν R m}
variable {I : Fin n → Finset Pt} {v τ : Fin n → Pt} {i : Fin n}

def panels (G : Gauge ν R m) (I : Fin n → Finset Pt) (τ : Fin n → Pt) (i : Fin n) : Panel :=
  ⟨I i,τ i,G.ramp,m,G.cut⟩

/-- Each solid piece records the indices retained after clipping by
actual positions, and one original site per retained index. The central
set I is fixed, whereas these larger lists may depend on the shifts. -/
structure Pieces (B : Bulk ℝ) (Y : Layer) (E : Set Pt) (G : Gauge ν R m)
    (I : Fin n → Finset Pt) (v : Fin n → Pt) where
  A : Frame
  cut : ∀ x ∈ Y.X, Y.point x ∈ E ↔ inSquare ν (2*G.a) (A.place x)
  list : Fin n → Finset Pt
  start : Fin n → Pt → Pt
  grid : ∀ i, ∀ p ∈ list i, Lattice B.b p
  source : ∀ i, ∀ p ∈ list i, start i p ∈ Y.X
  matchAt : ∀ i, ∀ p ∈ list i, d2 (A.place (start i p)) (plusP p (v i)) ≤ accuracy m
  inner : ∀ i, ∀ p ∈ list i, ¬ inSquare ν (2*G.a) (blend G.ramp p (A.place (start i p)))
  outer : ∀ i, ∀ p ∈ list i,
    radius ν (blend G.ramp p (A.place (start i p))) < G.a+thickness m
  gap : ∀ i j, i ≠ j → ∀ p ∈ list i, ∀ q ∈ list j,
    1 ≤ d2 (blend G.ramp p (A.place (start i p))) (blend G.ramp q (A.place (start j q)))
  middle : ∀ i, I i ⊆ list i
  full : ∀ i, ∀ p ∈ I i, ∀ a ∈ latticeBox B.b m, plusP p a ∈ list i

namespace Pieces

variable (D : Pieces B Y E G I v)

def site (i : Fin n) (p : Pt) := blend G.ramp p (D.A.place (D.start i p))

def strip := Finset.univ.biUnion fun i => (D.list i).image (D.site i)

theorem mem_strip : x ∈ D.strip ↔ ∃ i, ∃ p ∈ D.list i, D.site i p = x := by
  simp [strip]

theorem placed (hp : p ∈ D.list i) : D.site i p ∈ D.strip :=
  D.mem_strip.mpr ⟨i,p,hp,rfl⟩

theorem close (hp : p ∈ D.list i) :
    d2 (D.site i p) (flow G.ramp (v i) p) ≤ accuracy m :=
  blend_close (G.range _) (D.matchAt _ _ hp)

variable (hb : B.correct) (hv : ∀ i, norm2 (v i) ≤ 4)

include hb hv in
theorem distinct (hp : p ∈ D.list i) (hq : q ∈ D.list i) (hn : p ≠ q) :
    855^2 ≤ (1000:ℝ)^2*d2 (D.site i p) (D.site i q) :=
  flow_separated G.slow (hv i)
    (latticeSep hb.2.1 (D.grid i _ hp) (D.grid i _ hq) hn) (D.close hp) (D.close hq)

def fill (hb : B.correct) (hv : ∀ i, norm2 (v i) ≤ 4) : Fill B Y E G where
  A := D.A
  exact := D.cut
  strip := D.strip
  out := by
    intro x hx
    obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp hx
    exact D.inner _ _ hp
  top := by
    intro x hx
    obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp hx
    exact D.outer _ _ hp
  sep := by
    intro x hx y hy hn
    obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp hx
    obtain ⟨j,q,hq,rfl⟩ := D.mem_strip.mp hy
    by_cases h : i = j
    · subst j
      exact D.distinct hb hv hp hq (fun e => hn (congrArg _ e))
    have h₁ : 1 ≤ d2 (D.site i p) (D.site j q) := D.gap i j h p hp q hq
    linarith only [h₁]
  lower := by
    intro x hx hl
    obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp hx
    exact ⟨_,D.source _ _ hp,(G.lower_plateau (hv i) (D.matchAt i p hp) hl).symm⟩
  upper := by
    intro x hx hh
    obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp hx
    rw [site,G.upper_plateau (hv i) (D.matchAt i p hp) hh]
    exact D.grid _ _ hp

def central := Finset.univ.biUnion fun i => (I i).image (D.site i)

theorem member (hp : p ∈ I i) : D.site i p ∈ D.central :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩

theorem central_sub : D.central ⊆ D.strip := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact D.placed (D.middle i hp)

theorem disjoint : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
    (fun i => (I i).image (D.site i)) := by
  intro i _ j _ hn
  rw [Function.onFun,Finset.disjoint_left]
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
  have h : 1 ≤ d2 (D.site i p) (D.site j q) :=
    D.gap i j hn p (D.middle i hp) q (D.middle j hq)
  norm_num [he,d2,csub,norm2,dot] at h

theorem apart : Disjoint ((old Y E).image D.A.place) D.central := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,p,hp,rfl⟩ := D.mem_strip.mp (D.central_sub hy)
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hx
  obtain ⟨hz,hm⟩ := Finset.mem_filter.mp hz
  have h := (D.cut z (List.mem_toFinset.mp hz)).mp hm
  rw [he] at h
  exact D.inner i p hp h

end Pieces

end

section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {E : Set Pt} {ν p q x : Pt} {R b K : ℝ}
variable {m n : ℕ} {G : Gauge ν R m} {C : Cell B ν}
variable {I : Fin n → Finset Pt} {v : Fin n → Pt} {i : Fin n} {bad : Finset Pt}

namespace Pieces

variable (D : Pieces B Y E G I v) (hb : B.correct) (hv : ∀ i, norm2 (v i) ≤ 4)

/-- The only local checks beyond the fixed central pieces concern
shallow, non-exceptional sites. All tests ask for forward matches. -/
structure Tests (D : Pieces B Y E G I v) (hb : B.correct) (hv : ∀ i, norm2 (v i) ≤ 4)
    (bad : Finset Pt) : Prop where
  retained : ∀ x ∈ old Y E, G.shallow (D.A.place x) → D.A.place x ∉ bad →
    (D.fill hb hv).Unchanged x
  added : ∀ x, (D.fill hb hv).Has x → x ∉ (D.fill hb hv).kept → x ∉ D.central →
    G.shallow x → x ∉ bad → (D.fill hb hv).Flat x

theorem center (hc : C.l = G.side) (hw : ∀ x, C.member x ↔ (D.fill hb hv).Has x)
    (hp : p ∈ I i) : D.site i p ∈ C.X := by
  have h := (hw _).mpr (Or.inr (Or.inl (D.placed (D.middle i hp))))
  refine h.resolve_right (fun ho => ho.2 ?_)
  rw [hc]
  apply inside_of_radius
  have ht : radius ν (D.site i p) < G.a + thickness m := D.outer i p (D.middle i hp)
  unfold Gauge.side
  linarith only [G.large,G.wide,ht]

theorem matched (hc : C.l = G.side) (hw : ∀ x, C.member x ↔ (D.fill hb hv).Has x)
    (bad : Finset Pt) (τ : Fin n → Pt) (i : Fin n) :
    (panels G I τ i).Match C (v i) (D.site i) (G.depth (bad \ D.central)) := by
  refine ⟨?_,fun _ h => D.center hb hv hc hw h,?_,?_⟩
  · intro p hp q hq he
    by_contra hn
    have h := D.distinct hb hv (D.middle i hp) (D.middle i hq) hn
    norm_num [he,d2,csub,norm2,dot] at h
  · intro p hp
    have hh := (D.fill hb hv).strip_shallow (D.placed (D.middle i hp))
    have he : D.site i p ∉ bad \ D.central :=
      fun h => (Finset.mem_sdiff.mp h).2 (D.member hp)
    rw [Gauge.depth,if_neg hh.1,if_neg hh.2,if_neg he]
    rfl
  intro p hp a ha
  by_cases he : a = origin
  · subst a
    exact ⟨_,Or.inl (D.center hb hv hc hw hp),by
      simp [Panel.step,d2,CloseBond,csub,norm2,dot,plusP,origin,scale]⟩
  have hq := D.full i p hp a ha
  have heq : 1 ≤ d2 p (plusP p a) := by
    rw [plusDist,← distZero]
    exact latticeSep hb.2.1 (boxLattice _ _ _ ha) (latticeOrigin _) he
  have hn := close_flow G.slow (hv i) heq (D.close (D.middle i hp)) (D.close hq)
  rw [show csub (plusP p a) p = a by ext <;> simp [csub,plusP]] at hn
  exact ⟨D.site i (plusP p a),(hw _).mpr (Or.inr (Or.inl (D.placed hq))),hn⟩

def assemble (hc : C.l = G.side) (hw : ∀ x, C.member x ↔ (D.fill hb hv).Has x)
    (ht : D.Tests hb hv bad) (τ : Fin n → Pt) : Join Y E C (panels G I τ) v where
  A := D.A
  q := D.site
  depth := G.depth (bad \ D.central)
  inside := by
    intro x hx
    have hk : D.A.place x ∈ (D.fill hb hv).kept := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have h := (hw _).mpr (Or.inl hk)
    refine h.resolve_right (fun ho => ho.2 ?_)
    rw [hc]
    apply inside_of_radius
    have hr := (D.fill hb hv).old_radius hk
    unfold Gauge.side
    linarith only [G.large,hr]
  same := by
    intro x hx
    have hk : D.A.place x ∈ (D.fill hb hv).kept := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    apply (D.fill hb hv).inner_test hw hk
    intro hs hn
    exact ht.retained x hx hs (fun h =>
      hn (Finset.mem_sdiff.mpr ⟨h,Finset.disjoint_left.mp D.apart hk⟩))
  core := D.matched hb hv hc hw bad τ
  disjoint := D.disjoint
  apart := D.apart
  rest := by
    intro x hx ho hn
    have hh := (hw x).mp (Or.inl hx)
    apply (D.fill hb hv).new_test hb hw hh ho
    intro hs he
    exact ht.added x hh ho hn hs (fun h => he (Finset.mem_sdiff.mpr ⟨h,hn⟩))

theorem build (hs : Loose Y.X) (ht : D.Tests hb hv bad) (hK : 0 < K)
    (hk : 10000000 ≤ K) (hp : (bad.card:ℝ) ≤ (profile m hK G.pos b).bad)
    (τ : Fin n → Pt) :
    ∃ C : Cell B ν, ∃ J : Join Y E C (panels G I τ) v, C.l = G.side ∧
      (profile m hK G.pos b).Covers C.X.toFinset J.depth := by
  obtain ⟨C,hc,hw⟩ := (D.fill hb hv).make hb hs
  have hbad : ((bad \ D.central).card:ℝ) ≤ (profile m hK G.pos b).bad :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hp
  refine ⟨C,D.assemble hb hv hc hw ht τ,hc,G.shell_count hK hk hbad (cellSep C.ok) ?_ ?_⟩
  · rw [← hc]; exact C.ok.2.1
  · intro x hx h
    exact ((D.fill hb hv).exterior ((hw _).mp (Or.inl hx)) (G.far_out h)).2

end Pieces

end

end PlanarLJ.Cap.Rim
