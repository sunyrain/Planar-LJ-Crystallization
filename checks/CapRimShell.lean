import CapRimJoin

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
def Bound (p : Pt → Prop) (r : ℝ) :=
  ∀ S : Config ℝ, Sep (1/2) S → (∀ x ∈ S, p x) → (S.length:ℝ) ≤ r

theorem Bound.join {p q : Pt → Prop} {a b : ℝ} (h : Bound p a) (k : Bound q b) :
    Bound (fun x => p x ∨ q x) (a+b) := by
  intro X hx hX
  obtain ⟨Y,Z,hp,hy,hz⟩ := PlanarLJ.Analysis.partition X p
  obtain ⟨sy,sz,_,hZ⟩ := sepPart hx hp
  rw [lengthPart hp,Nat.cast_add]
  exact add_le_add (h _ sy hy) (k _ sz (fun z hm => (hX z (hZ z hm)).resolve_left (hz z hm)))

theorem Bound.sub {p q : Pt → Prop} {a b : ℝ} (h : Bound p a) (hle : a ≤ b)
    (hin : ∀ x, q x → p x) : Bound q b := by
  intro X hx hX
  exact (h _ hx (fun x hh => hin x (hX x hh))).trans hle

theorem Bound.gate {p : Pt → Prop} {a : ℝ} (h : Bound p a) (c : Prop) [Decidable c] :
    Bound (fun x => c ∧ p x) (if c then a else 0) := by
  split
  · exact h.sub le_rfl (fun _ hx => hx.2)
  · rename_i hc
    intro X _ hX
    cases X with
    | nil => simp
    | cons x _ => exact False.elim (hc (hX x List.mem_cons_self).1)

theorem Bound.use {p : Pt → Prop} {c : ℝ} (h : Bound p c) {X : Config ℝ}
    (hs : Sep (1/2) X) {q : Pt → Prop} [DecidablePred q]
    (hp : ∀ x ∈ X, q x → p x) : ((X.toFinset.filter q).card:ℝ) ≤ c := by
  let S := X.toFinset.filter q
  have hh (x) (hx : x ∈ S.toList) := Finset.mem_filter.mp (Finset.mem_toList.mp hx)
  have hsep : Sep (1/2) S.toList :=
    ⟨S.nodup_toList,fun x hx y hy =>
      hs.2 _ (List.mem_toFinset.mp (hh x hx).1) _ (List.mem_toFinset.mp (hh y hy).1)⟩
  rw [← Finset.length_toList S]
  exact h _ hsep (fun x hx => hp _ (List.mem_toFinset.mp (hh x hx).1) (hh x hx).2)

theorem box_bound {f g : Pt → ℝ} (ax : Axes f g) (u v : ℝ) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Bound (fun x => |f x-u| ≤ a ∧ |g x-v| ≤ b) (144*a*b) := by
  intro X hx hX
  obtain ⟨m,hm,hml,hmu⟩ := nearNat realField (show 1 ≤ 6*a by linarith)
  obtain ⟨n,hn,hnl,hnu⟩ := nearNat realField (show 1 ≤ 6*b by linarith)
  have h : X.length ≤ m*n := by
    apply columnCount f (column g (1/2) (3*(v-b)) n) n (by norm_num) _ m hm
      (3*(u-a)) _ hx
    · intro x h
      obtain ⟨hl,hr⟩ := hX x h
      rw [abs_le] at hl hr
      unfold column
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    intro w Y hy hY
    rw [← Nat.mul_one n]
    apply columnCount g (column f (1/2) w 1) 1 (by norm_num) _ n hn
      (3*(v-b)) _ hy (fun y h => (hY y h).symm)
    intro z Z hz hZ
    exact rotatedCell ax (by norm_num) hz (fun y h => (hZ y h).symm)
  rw [natR_real] at hmu hnu
  apply le_trans (show (X.length:ℝ) ≤ m*(n:ℝ) by exact_mod_cast h)
  exact (mul_le_mul hmu hnu (by positivity) (by linarith)).trans_eq (by ring)

def radius (ν x : Pt) := max |dot x ν| |cross ν x|

theorem signed_strips {f g : Pt → ℝ} (ax : Axes f g) (u v : ℝ) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Bound (fun x => abs (|f x| - u) ≤ a ∧ |g x-v| ≤ b) (288*a*b) := by
  apply ((box_bound ax u v ha hb).join (box_bound ax (-u) v ha hb)).sub (by linarith)
  intro x hx
  rcases le_total 0 (f x) with h|h
  · rw [abs_of_nonneg h] at hx
    exact Or.inl hx
  · rw [abs_of_nonpos h,show -f x-u = -(f x- -u) by ring,abs_neg] at hx
    exact Or.inr hx

theorem annulus {ν : Pt} (hu : unit ν) (u : ℝ) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Bound (fun x => |radius ν x-u| ≤ a ∧ radius ν x ≤ b) (576*a*b) := by
  apply ((signed_strips (frame hu) u 0 ha hb).join
    (signed_strips (reverseFrame (frame hu)) u 0 ha hb)).sub (by linarith)
  intro x hx
  obtain ⟨h,h'⟩ := hx
  have h₁ := (max_le_iff.mp h').1
  have h₂ := (max_le_iff.mp h').2
  unfold radius at h
  rcases max_choice |dot x ν| |cross ν x| with e|e
  · rw [e] at h
    exact Or.inl ⟨h,by simpa only [sub_zero] using h₂⟩
  · rw [e] at h
    exact Or.inr ⟨h,by simpa only [sub_zero] using h₁⟩

end

section
open Classical

def thickness (m : ℕ) : ℝ := 512*((m:ℝ)+1)

theorem thick_lower (m : ℕ) : 4*m+8 ≤ thickness m := by
  unfold thickness
  linarith [Nat.cast_nonneg (α:=ℝ) m]

/-- The observed half-side is a. The outer cell adds a strip of width
4√R on each side. Its transition region has width t. -/
structure Gauge (ν : Pt) (R : ℝ) (m : ℕ) where
  a : ℝ
  unit : PlanarLJ.Model.unit ν
  pos : 0 < R
  cut : 0 < m
  low : R ≤ 2*a
  high : a ≤ R
  wide : thickness m ≤ √R

variable {R : ℝ} {m : ℕ} {ν x y : Pt}

theorem radius_abs (ν x : Pt) :
    |dot x ν| ≤ radius ν x ∧ |cross ν x| ≤ radius ν x :=
  ⟨le_max_left _ _,le_max_right _ _⟩

theorem radius_step (hu : unit ν) {t : ℝ} (ht : 0 ≤ t) (hd : d2 x y ≤ t*t) :
    radius ν x ≤ radius ν y+t := by
  obtain ⟨ha,hb⟩ := projections (frame hu) ht hd
  obtain ⟨ha',hb'⟩ := radius_abs ν y
  rw [abs_le] at ha' hb'
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem radius_in {l : ℝ} (h : inSquare ν l x) : radius ν x ≤ l/2 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem inside_of_radius {l : ℝ} (h : radius ν x < l/2) : inSquare ν l x := by
  obtain ⟨ha,hb⟩ := radius_abs ν x
  rw [abs_le] at ha hb
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

namespace Gauge

variable (G : Gauge ν R m)

def side := 2*G.a+8*√R

include G in
theorem large : 1 ≤ √R := by
  linarith only [G.wide,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]

include G in
theorem sqrt_le : √R ≤ R := by nlinarith [G.large,Real.sq_sqrt G.pos.le]

theorem wide_core : 2*(m:ℝ)+3 < G.a := by
  linarith only [G.low,G.wide,G.sqrt_le,thick_lower m]

theorem side_pos : 0 < G.side := by unfold side; linarith only [G.low,G.pos,G.large]

theorem collar : thickness m + √G.side < 4*√R := by
  have h : G.side < (3*√R)^2 := by
    unfold side
    linarith only [G.high,Real.sq_sqrt G.pos.le,G.pos,
      show 8*√R < 7*R by
        nlinarith only [Real.sq_sqrt G.pos.le,
          show 2 ≤ √R by linarith only [G.wide,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]]]
  linarith only [G.wide,(Real.sqrt_lt' (by linarith only [G.large] : 0 < 3*√R)).mpr h]

def deep (x : Pt) := radius ν x + 2*m + 1 ≤ G.a
def far (x : Pt) := G.a + thickness m + 2*m + 1 ≤ radius ν x
def shallow (x : Pt) := ¬G.deep x ∧ ¬G.far x

def before (x : Pt) := ⌊(G.a - radius ν x)/2⌋₊
def radial (x : Pt) := ⌊(radius ν x - G.a - thickness m)/2⌋₊
def phase (ν x : Pt) := ⌊(-dot x ν - 1)/2⌋₊

def depth (bad : Finset Pt) (x : Pt) :=
  if G.deep x then G.before x else
  if G.far x then min (G.radial x) (phase ν x) else if x ∈ bad then 0 else m

theorem deep_inside (h : G.deep x) : inSquare ν (2*G.a) x := by
  unfold deep at h
  exact inside_of_radius (by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem far_out (h : G.far x) : G.a + thickness m ≤ radius ν x := by
  unfold far at h
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem small_of_inside (h : inSquare ν (2*G.a) x) : ¬G.far x := by
  intro hh
  linarith only [G.far_out hh,radius_in h,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]

theorem deep_level (h : G.deep x) :
    m ≤ G.before x ∧ radius ν x+2*G.before x ≤ G.a ∧
      G.a < radius ν x+2*G.before x+2 := by
  unfold deep at h
  unfold before
  have h₁ := Nat.floor_le (by linarith [Nat.cast_nonneg (α:=ℝ) m] :
    0 ≤ (G.a-radius ν x)/2)
  have h₂ := Nat.lt_floor_add_one ((G.a-radius ν x)/2)
  exact ⟨Nat.le_floor (by linarith),by linarith,by linarith⟩

theorem far_level (h : G.far x) :
    m ≤ G.radial x ∧ G.a+thickness m+2*G.radial x ≤ radius ν x ∧
      radius ν x < G.a+thickness m+2*G.radial x+2 := by
  unfold far at h
  unfold radial
  have h₁ := Nat.floor_le (by linarith [Nat.cast_nonneg (α:=ℝ) m] :
    0 ≤ (radius ν x-G.a-thickness m)/2)
  have h₂ := Nat.lt_floor_add_one ((radius ν x-G.a-thickness m)/2)
  exact ⟨Nat.le_floor (by linarith),by linarith,by linarith⟩

theorem phase_band (h : dot x ν < 0) : |dot x ν+2*phase ν x| ≤ 3 := by
  have h₂ := Nat.lt_floor_add_one ((-dot x ν-1)/2)
  change (-dot x ν-1)/2 < (phase ν x:ℝ)+1 at h₂
  refine abs_le.mpr ⟨by linarith,?_⟩
  rcases Nat.eq_zero_or_pos (phase ν x) with h₀|h₀
  · rw [h₀,Nat.cast_zero]; linarith
  have h₁ := (Nat.le_floor_iff' h₀.ne').mp (le_refl (phase ν x))
  linarith

end Gauge

end

section
variable {R K b : ℝ} {m : ℕ} {ν x : Pt} {bad : Finset Pt}

theorem finite_bound {S : Finset Pt} {r : ℝ} (h : (S.card:ℝ) ≤ r) :
    Bound (fun x => x ∈ S) r := by
  intro X hx hs
  have hi : X.toFinset ⊆ S := fun x h => hs x (List.mem_toFinset.mp h)
  have hc := Finset.card_le_card hi
  rw [List.toFinset_card_of_nodup hx.1] at hc
  exact (Nat.cast_le.mpr hc).trans h

namespace Gauge

variable (G : Gauge ν R m)

def belt (ν : Pt) (R a : ℝ) (m : ℕ) (x : Pt) :=
  |radius ν x-a| ≤ 516*((m:ℝ)+1) ∧ radius ν x ≤ 5*R

def shells (j : ℕ) (x : Pt) :=
  ((|radius ν x-(G.a-2*j)| ≤ 2 ∧ radius ν x ≤ 5*R) ∨
   (|radius ν x-(G.a+thickness m+2*j)| ≤ 2 ∧ radius ν x ≤ 5*R)) ∨
   (|dot x ν- -(2*j)| ≤ 3 ∧ |cross ν x-0| ≤ 5*R)

def ends (j : ℕ) (x : Pt) :=
  abs (|cross ν x| - G.a) ≤ 4*√R ∧ |dot x ν- -(2*j)| ≤ 3

def cover (bad : Finset Pt) (j : ℕ) (x : Pt) :=
  (((0 = j ∧ x ∈ bad) ∨ (m = j ∧ belt ν R G.a m x)) ∨
    (m ≤ j ∧ G.shells j x)) ∨ G.ends j x

theorem classify (h : inSquare ν G.side x) (hp : G.far x → dot x ν < 0)
    (bad : Finset Pt) : G.cover bad (G.depth bad x) x := by
  have hu := radius_in h
  unfold side at hu
  have hR : radius ν x ≤ 5*R := by linarith only [hu,G.high,G.sqrt_le]
  unfold depth
  by_cases hi : G.deep x
  · rw [if_pos hi]
    obtain ⟨hm,hl,hr⟩ := G.deep_level hi
    exact Or.inl (Or.inr ⟨hm,Or.inl (Or.inl ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hR⟩)⟩)
  rw [if_neg hi]
  by_cases ho : G.far x
  · rw [if_pos ho]
    obtain ⟨hm,hl,hr⟩ := G.far_level ho
    rcases le_total (G.radial x) (phase ν x) with hs|hs
    · rw [min_eq_left hs]
      exact Or.inl (Or.inr ⟨hm,Or.inl (Or.inr ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hR⟩)⟩)
    rw [min_eq_right hs]
    have hd : |dot x ν- -(2*phase ν x)| ≤ 3 := by
      rw [sub_neg_eq_add]; exact phase_band (hp ho)
    obtain ⟨_,hc⟩ := radius_abs ν x
    rcases le_or_gt m (phase ν x) with ha|ha
    · exact Or.inl (Or.inr ⟨ha,Or.inr ⟨hd,by simpa only [sub_zero] using hc.trans hR⟩⟩)
    have hh : (phase ν x:ℝ) < m := by exact_mod_cast ha
    have hn : |dot x ν| < G.a := by
      rw [abs_of_neg (hp ho)]
      linarith only [(abs_le.mp hd).1,hh,G.wide_core]
    have ht : G.a ≤ |cross ν x| :=
      (le_max_iff.mp (show G.a ≤ radius ν x from
        by linarith only [G.far_out ho,thick_lower m,Nat.cast_nonneg (α:=ℝ) m])).resolve_left hn.not_ge
    exact Or.inr ⟨abs_le.mpr ⟨by linarith only [ht,G.large],by linarith only [hc,hu]⟩,hd⟩
  rw [if_neg ho]
  by_cases hb : x ∈ bad
  · rw [if_pos hb]
    exact Or.inl (Or.inl (Or.inl ⟨rfl,hb⟩))
  rw [if_neg hb]
  unfold deep at hi
  unfold far thickness at ho
  refine Or.inl (Or.inl (Or.inr ⟨rfl,abs_le.mpr ?_,hR⟩))
  constructor <;> linarith only [hi,ho,Nat.cast_nonneg (α:=ℝ) m]

theorem cover_bound (hK : 0 < K) (hk : 10000000 ≤ K)
    (hb : (bad.card:ℝ) ≤ (profile m hK G.pos b).bad) (j : ℕ) :
    Bound (G.cover bad j) ((profile m hK G.pos b).allowance j) := by
  have hR : 1 ≤ 5*R := by linarith only [G.large,G.sqrt_le]
  have hT : 1 ≤ 516*((m:ℝ)+1) := by linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have h1 : Bound (belt ν R G.a m) (K*R*(m+1)) := by
    apply (annulus G.unit G.a hT hR).sub _ (fun _ h => h)
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg G.pos.le
      (show 0 ≤ (m:ℝ)+1 by positivity)),mul_nonneg G.pos.le
        (show 0 ≤ (m:ℝ)+1 by positivity)]
  have h2 : Bound (G.shells j) (K*R) := by
    apply (((annulus G.unit (G.a-2*j) (by norm_num : (1:ℝ) ≤ 2) hR).join
      (annulus G.unit (G.a+thickness m+2*j) (by norm_num : (1:ℝ) ≤ 2) hR)).join
        (box_bound (frame G.unit) (-(2*j)) 0 (by norm_num : (1:ℝ) ≤ 3) hR)).sub _
        (fun _ h => h)
    linarith only [mul_le_mul_of_nonneg_right hk G.pos.le,G.pos]
  have h3 : Bound (G.ends j) (K*√R) := by
    apply (signed_strips (reverseFrame (frame G.unit)) G.a (-(2*j))
      (by linarith only [G.large] : 1 ≤ 4*√R) (by norm_num : (1:ℝ) ≤ 3)).sub _ (fun _ h => h)
    linarith only [mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg R),G.large]
  exact ((((finite_bound hb).gate (0=j)).join (h1.gate (m=j))).join (h2.gate (m≤j))).join h3

theorem shell_count (hK : 0 < K) (hk : 10000000 ≤ K)
    (hb : (bad.card:ℝ) ≤ (profile m hK G.pos b).bad)
    {X : Config ℝ} (hs : Sep (1/2) X)
    (hi : ∀ x ∈ X, inSquare ν G.side x) (hp : ∀ x ∈ X, G.far x → dot x ν < 0) :
    (profile m hK G.pos b).Covers X.toFinset (G.depth bad) := by
  intro j
  apply (G.cover_bound hK hk hb j).use hs
  intro x hx h
  rw [← h]
  exact G.classify (hi x hx) (hp x hx) bad

end Gauge

end

end PlanarLJ.Cap.Rim
