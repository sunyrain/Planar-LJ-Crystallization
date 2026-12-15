import WindowAudit.Local
import Mathlib.Tactic.LinearCombination

/-! A quantitative form of §3.2. Coordinates are rotated so that the
    starting edge has direction 1, with its starting point at 0.
    The local input is a near-equilateral triangle on BOTH sides of
    each incident near-unit ray. It is needed only in the marked window. -/
noncomputable section
namespace WindowAudit

def root60 : ℂ := ⟨1/2,b⟩
def hexPoint (u : Z) : ℂ := (u.1:ℂ) + (u.2:ℂ)*root60
def axisStep (w : ℂ) : Prop :=
  w = 1 ∨ w = -1 ∨ w = root60 ∨ w = -root60
def singleTurn (t : ℂ) : Prop := t = root60 ∨ t = 1-root60
def closeBond (δ r : ℝ) : Prop := |r-1| ≤ δ
def incidentRay (A : Set ℂ) (δ : ℝ) (x d : ℂ) : Prop :=
  ‖d‖ = 1 ∧ ∃ r : ℝ, closeBond δ r ∧ x + (r:ℂ)*d ∈ A

/-- In the frame of a ray of length r, the next edge is s*z.
    The sign of the imaginary part specifies the side of the edge. -/
def triangleStars (A : Set ℂ) (δ H : ℝ) (c : ℂ) : Prop :=
  ∀ x ∈ A, ‖x-c‖ ≤ H → ∀ (d : ℂ) (r : ℝ), ‖d‖ = 1 → closeBond δ r →
    x + (r:ℂ)*d ∈ A → ∀ t, singleTurn t →
      ∃ (z : ℂ) (s : ℝ), ‖z‖ = 1 ∧ 0 ≤ t.im*z.im ∧ closeBond δ s ∧
        closeBond δ ‖(s:ℂ)*z-r‖ ∧ x + (s:ℂ)*(z*d) ∈ A

theorem hexPoint_sq (u : Z) : ‖hexPoint u‖^2 = Q u := by
  simp only [Complex.sq_norm,Complex.normSq_apply,hexPoint,root60,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Q]
  linear_combination (u.2:ℝ)^2 * bsq

theorem hex_cover (x : ℂ) : ∃ u : Z, ‖x-hexPoint u‖ ≤ 7/10 := by
  let j := round (x.im/b)
  let i := round (x.re - (j:ℝ)/2)
  have hr : |x.re - (j:ℝ)/2 - (i:ℝ)| ≤ 1/2 := abs_sub_round _
  have hi : |x.im - (j:ℝ)*b| ≤ b/2 := by
    have hp := bpos
    have h : |x.im / b - (j:ℝ)| ≤ 1/2 := abs_sub_round _
    have h' := mul_le_mul_of_nonneg_right h hp.le
    rw [← abs_of_pos hp,← abs_mul,sub_mul] at h'
    rw [abs_of_pos hp,div_mul_cancel₀ _ hp.ne'] at h'
    linarith
  refine ⟨(i,j), ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 7/10)]
  simp only [Complex.sq_norm,Complex.normSq_apply,hexPoint,root60,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₁ h₂
  linarith only [h₁,h₂,bsq]

theorem lattice_budget {u : Z} {L : ℝ} (hp : 1 ≤ L) (h : ‖hexPoint u‖ ≤ L+2) :
    ((u.1.natAbs+u.2.natAbs:ℕ):ℝ) ≤ 2*(L+2) := by
  rw [Nat.cast_add,Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs]
  have hq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [hexPoint_sq] at hq
  rw [← sq_le_sq₀ (by positivity) (by linarith)]
  have ha : (|(u.1:ℝ)|+|(u.2:ℝ)|)^2 ≤ 2*((u.1:ℝ)^2+(u.2:ℝ)^2) := by
    nlinarith only [sq_nonneg (|(u.1:ℝ)|-|(u.2:ℝ)|),sq_abs (u.1:ℝ),sq_abs (u.2:ℝ)]
  linarith only [ha,hq,Q_control u]

theorem root60_sq : root60^2 = root60 - 1 := by
  apply Complex.ext
  · simp [sq,root60,Complex.mul_re]
    nlinarith [bsq]
  · simp [sq,root60,Complex.mul_im]
    ring

theorem turn_coords {t : ℂ} (ht : singleTurn t) : t.re = 1/2 ∧ t.im^2 = 3/4 ∧ ‖t‖ = 1 := by
  have hh : t.re = 1/2 ∧ t.im^2 = 3/4 := by
    rcases ht with rfl|rfl
    · exact ⟨rfl,bsq⟩
    · simp [root60,bsq]
      norm_num
  refine ⟨hh.1,hh.2,?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,Complex.normSq_apply,hh.1]
  linarith [hh.2]

private theorem bond_squared {δ r : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/50) (h : closeBond δ r) :
    |r^2-1| ≤ (101/50)*δ := by
  have ha := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]

theorem turn_cosine {δ r s : ℝ} {z : ℂ} (hd : 0 ≤ δ) (hu : δ ≤ 1/50)
    (hr : closeBond δ r) (hs : closeBond δ s) (hz : ‖z‖=1)
    (he : closeBond δ ‖(s:ℂ)*z-r‖) : |z.re-1/2| ≤ 9/2*δ := by
  have hn : z.re^2 + z.im^2 = 1 := by
    have hn := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at hn
    linarith
  have hb : ‖(s:ℂ)*z-r‖^2 = s^2+r^2-2*r*s*z.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im]
    linear_combination s^2 * hn
  have h₁ := abs_le.mp (bond_squared hd hu hr)
  have h₂ := abs_le.mp (bond_squared hd hu hs)
  have h₃ := abs_le.mp (bond_squared hd hu he)
  rw [hb] at h₃
  have hr' := abs_le.mp hr
  have hs' := abs_le.mp hs
  have hrs : (1-δ)^2 ≤ r*s ∧ r*s ≤ (1+δ)^2 := by
    rw [sq,sq]
    constructor <;> gcongr <;> linarith
  have h₄ : |r*s - 1| ≤ (101/50)*δ := by
    rw [abs_le]; constructor <;> nlinarith
  have hr0 : 0 < 2*r*s := by nlinarith
  apply le_of_mul_le_mul_left _ hr0
  rw [← abs_of_pos hr0,← abs_mul,abs_of_pos hr0,abs_le]
  have h₅ : (24/25:ℝ) ≤ r*s := by nlinarith
  have h₆ := mul_le_mul_of_nonneg_right h₅ hd
  constructor <;> linarith only [h₁,h₂,h₃,abs_le.mp h₄,h₆,hd]

theorem turn_chord {δ : ℝ} {t z : ℂ} (hd : 0 ≤ δ) (hu : δ ≤ 1/50)
    (ht : singleTurn t) (hz : ‖z‖=1) (hside : 0 ≤ t.im*z.im)
    (hc : |z.re-1/2| ≤ 9/2*δ) : ‖z-t‖ ≤ 6*δ := by
  obtain ⟨ht1,ht2,_⟩ := turn_coords ht
  have hn : z.re^2 + z.im^2 = 1 := by
    have hn := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at hn
    linarith
  have hr := abs_le.mp hc
  have hr' : |z.re+1/2| ≤ 11/10 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : 4/5 ≤ |z.im| := by
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg _),sq_abs]
    nlinarith
  have h₂ : 4/5 ≤ |t.im| := by
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg _),sq_abs]
    linarith
  have hp : 8/5 ≤ |z.im+t.im| := by
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg _),sq_abs]
    have hm : |z.im| * |t.im| = t.im*z.im := by
      rw [← abs_mul,mul_comm z.im,abs_of_nonneg hside]
    nlinarith only [sq_abs z.im,sq_abs t.im,hm,h₁,h₂]
  have hi : |z.im-t.im| ≤ 7/2*δ := by
    apply le_of_mul_le_mul_right _ (show 0 < |z.im+t.im| by linarith)
    have he : (z.im-t.im)*(z.im+t.im) = -(z.re-1/2)*(z.re+1/2) := by linarith
    rw [← abs_mul,he,abs_mul,abs_neg]
    have h := mul_le_mul hc hr' (abs_nonneg _) (by positivity)
    linarith only [h,hd,mul_le_mul_of_nonneg_left hp hd]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 6*δ),Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,ht1]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h₃ h₄
  linarith only [h₃,h₄,sq_nonneg δ]

private theorem one_ray {A : Set ℂ} {δ H : ℝ} {x c d t : ℂ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1/50) (star : triangleStars A δ H c)
    (hx : x ∈ A) (hw : ‖x-c‖ ≤ H) (h : incidentRay A δ x d) (ht : singleTurn t) :
    ∃ e, incidentRay A δ x e ∧ ‖e-t*d‖ ≤ 6*δ := by
  obtain ⟨hu1,r,hr,hp⟩ := h
  obtain ⟨z,s,hz,hside,hs,he,ha⟩ := star x hx hw d r hu1 hr hp t ht
  refine ⟨z*d, ⟨by rw [norm_mul,hz,hu1,one_mul],s,hs,ha⟩,?_⟩
  rw [← sub_mul,norm_mul,hu1,mul_one]
  exact turn_chord hd hu ht hz hside (turn_cosine hd hu hr hs hz he)

theorem successive_rays {A : Set ℂ} {δ H : ℝ} {x c d t : ℂ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1/50) (star : triangleStars A δ H c)
    (hx : x ∈ A) (hw : ‖x-c‖ ≤ H) (h : incidentRay A δ x d)
    (ht : singleTurn t) (k : ℕ) :
    ∃ e, incidentRay A δ x e ∧ ‖e-t^k*d‖ ≤ k*(6*δ) := by
  induction k with
  | zero => exact ⟨d,h,by simp⟩
  | succ k ih =>
    obtain ⟨e,he,hb⟩ := ih
    obtain ⟨f,hf,hc⟩ := one_ray hd hu star hx hw he ht
    refine ⟨f,hf,?_⟩
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub f (t*e) _).trans ?_
    rw [← mul_sub,norm_mul,(turn_coords ht).2.2,one_mul]
    linarith

private theorem axis_neg {u : ℂ} (h : axisStep u) : axisStep (-u) := by
  rcases h with rfl|rfl|rfl|rfl <;> simp [axisStep]

private theorem axis_change {u v : ℂ} (h : axisStep u) (h' : axisStep v) :
    ∃ (t : ℂ) (k : ℕ), singleTurn t ∧ k ≤ 3 ∧ v = t^k * u := by
  have hh : root60^3 = -1 := by
    linear_combination (root60+1)*root60_sq
  have hq : (1-root60)^2 = -root60 := by linear_combination root60_sq
  have h1 : singleTurn root60 := Or.inl rfl
  have h2 : singleTurn (1-root60) := Or.inr rfl
  rcases h with rfl|rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl|rfl
  · exact ⟨_,0,h1,by decide,by ring⟩
  · exact ⟨_,3,h1,by decide,by rw [hh,mul_one]⟩
  · exact ⟨_,1,h1,by decide,by ring⟩
  · exact ⟨_,2,h2,by decide,by rw [hq,mul_one]⟩
  · exact ⟨_,3,h1,by decide,by rw [hh];ring⟩
  · exact ⟨_,0,h1,by decide,by ring⟩
  · exact ⟨_,2,h2,by decide,by rw [hq];ring⟩
  · exact ⟨_,1,h1,by decide,by ring⟩
  · exact ⟨_,1,h2,by decide,by linear_combination root60_sq⟩
  · exact ⟨_,2,h1,by decide,by rw [← pow_succ,hh]⟩
  · exact ⟨_,0,h1,by decide,by ring⟩
  · exact ⟨_,3,h1,by decide,by rw [hh];ring⟩
  · exact ⟨_,2,h1,by decide,by rw [mul_neg,← pow_succ,hh];ring⟩
  · exact ⟨_,1,h2,by decide,by linear_combination -root60_sq⟩
  · exact ⟨_,3,h1,by decide,by rw [hh];ring⟩
  · exact ⟨_,0,h1,by decide,by ring⟩

private theorem choose_axis {A : Set ℂ} {δ H : ℝ} {x c d a v : ℂ} {k : ℕ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1/50) (star : triangleStars A δ H c)
    (hx : x ∈ A) (hw : ‖x-c‖ ≤ H) (h : incidentRay A δ x d)
    (ha : axisStep a) (hv : axisStep v) (herr : ‖d-a‖ ≤ 18*k*δ) :
    ∃ e, incidentRay A δ x e ∧ ‖e-v‖ ≤ 18*((k:ℝ)+1)*δ := by
  obtain ⟨t,j,ht,hj,rfl⟩ := axis_change ha hv
  obtain ⟨e,he,hh⟩ := successive_rays hd hu star hx hw h ht j
  refine ⟨e,he,(norm_sub_le_norm_sub_add_norm_sub e (t^j*d) _).trans ?_⟩
  rw [← mul_sub,norm_mul,norm_pow,(turn_coords ht).2.2,one_pow,one_mul]
  have hh' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
  linarith only [hh,herr,mul_le_mul_of_nonneg_right hh' hd]

private theorem last_axis (u : Z) {k : ℕ} (h : u.1.natAbs+u.2.natAbs = k+1) :
    ∃ (v : Z) (a : ℂ), v.1.natAbs+v.2.natAbs = k ∧ axisStep a ∧
      hexPoint u = hexPoint v + a := by
  rcases u with ⟨i,j⟩
  change i.natAbs+j.natAbs = k+1 at h
  rcases lt_trichotomy 0 i with hi|hi|hi
  · refine ⟨(i-1,j),1,?_,Or.inl rfl,?_⟩
    · change (i-1).natAbs+j.natAbs = k; omega
    · simp [hexPoint];ring
  · by_cases hj : 0 < j
    · refine ⟨(i,j-1),root60,?_,Or.inr (Or.inr (Or.inl rfl)),?_⟩
      · change i.natAbs+(j-1).natAbs = k; omega
      · simp [hexPoint];ring
    · refine ⟨(i,j+1),-root60,?_,Or.inr (Or.inr (Or.inr rfl)),?_⟩
      · change i.natAbs+(j+1).natAbs = k; omega
      · simp [hexPoint];ring
  · refine ⟨(i+1,j),-1,?_,Or.inr (Or.inl rfl),?_⟩
    · change (i+1).natAbs+j.natAbs = k; omega
    · simp [hexPoint];ring

/-- Follow a path in the ideal lattice. Each step chooses at most three
    adjacent sectors of the current star. No global chart is assumed. -/
theorem follow_lattice {A : Set ℂ} {δ H : ℝ} {c : ℂ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1/50) (star : triangleStars A δ H c)
    (hc : ‖c‖ ≤ 102/100) (ha : 0 ∈ A) (h₀ : incidentRay A δ 0 1)
    (k : ℕ) (hk : 2*(k:ℝ)+2 ≤ H) (u : Z) (hn : u.1.natAbs+u.2.natAbs = k) :
    ∃ x ∈ A, ‖x‖ ≤ 102/100*k ∧ ‖x-hexPoint u‖ ≤ (9*(k:ℝ)^2+10*k)*δ ∧
      ∃ (d a : ℂ), incidentRay A δ x d ∧ axisStep a ∧ ‖d-a‖ ≤ 18*k*δ := by
  induction k generalizing u with
  | zero =>
    have hz : u = 0 := Prod.ext (by change u.1 = 0;omega) (by change u.2 = 0;omega)
    subst u
    refine ⟨0,ha,by simp,by simp [hexPoint],1,1,h₀,Or.inl rfl,by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    obtain ⟨v,a,hv,hw,he⟩ := last_axis u hn
    obtain ⟨x,hx,hxn,hxv,d,D,hr,hD,herr⟩ := ih (by linarith) v hv
    have hwin : ‖x-c‖ ≤ H := by linarith [norm_sub_le x c,Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨e,⟨he1,r,hb,hy⟩,hee⟩ := choose_axis hd hu star hx hwin hr hD hw herr
    have hrl := abs_le.mp hb
    have hrp : 0 ≤ r := by linarith
    have hlen : ‖(r:ℂ)*e‖ = r := by
      rw [norm_mul,he1,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hrp]
    have hdiff : ‖(r:ℂ)*e-a‖ ≤ δ + 18*((k:ℝ)+1)*δ := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ e _).trans (add_le_add ?_ hee)
      rw [← sub_one_mul,norm_mul,he1,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
      exact hb
    refine ⟨_,hy,?_,?_, -e,-a,?_,axis_neg hw,?_⟩
    · linarith [norm_add_le x ((r:ℂ)*e)]
    · rw [he,add_sub_add_comm]
      refine (norm_add_le _ _).trans ?_
      linarith only [hxv,hdiff]
    · refine ⟨by rw [norm_neg,he1],r,hb,?_⟩
      rwa [mul_neg,add_neg_cancel_right]
    · rwa [neg_sub_neg,norm_sub_rev]

/-- A full two-sided match of closed windows, allowing the partners
    to lie outside a window. Only stars two units inside H are used. -/
theorem two_sided_window {A : Set ℂ} {L H η δ : ℝ} {c : ℂ} {n : ℕ}
    (hL : 1 ≤ L) (hn : 2*(L+2) ≤ n) (hH : 2*(n:ℝ)+4 ≤ H)
    (hd : 0 ≤ δ) (he : η ≤ 1/5) (hs : 40*(n:ℝ)^2*δ ≤ η)
    (hc : ‖c‖ ≤ 102/100) (ha : 0 ∈ A) (h₀ : incidentRay A δ 0 1)
    (star : triangleStars A δ (H-2) c)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (855:ℝ)/1000 ≤ ‖x-y‖) :
    (∀ u : Z, ‖hexPoint u-c‖ ≤ L → ∃ x ∈ A, ‖x-hexPoint u‖ ≤ η/2) ∧
    (∀ x ∈ A, ‖x-c‖ ≤ L → ∃ u : Z, ‖x-hexPoint u‖ ≤ η/2) := by
  have hn1 : 1 ≤ (n:ℝ) := by linarith
  have hsq : 1 ≤ (n:ℝ)^2 := by nlinarith
  have hu : δ ≤ 1/50 := by nlinarith [mul_le_mul_of_nonneg_right hsq hd]
  have land (u : Z) (hp : ‖hexPoint u-c‖ ≤ L+7/10) :
      ∃ x ∈ A, ‖x-hexPoint u‖ ≤ η/2 := by
    have hq : ‖hexPoint u‖ ≤ L+2 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (hexPoint u) c 0
      rw [sub_zero,sub_zero] at hh
      linarith
    let k := u.1.natAbs + u.2.natAbs
    have hk : (k:ℝ) ≤ n := (lattice_budget hL hq).trans hn
    have hwin : 2*(k:ℝ)+2 ≤ H-2 := by linarith
    obtain ⟨x,hx,_,h₁,_⟩ := follow_lattice hd hu star hc ha h₀ k hwin u rfl
    have h₂ : 9*(k:ℝ)^2+10*k ≤ 20*(n:ℝ)^2 := by
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2]
    exact ⟨x,hx,by linarith only [h₁,hs,mul_le_mul_of_nonneg_right h₂ hd]⟩
  constructor
  · intro u hp
    exact land u (by linarith)
  · intro x hx hxw
    obtain ⟨u,hu'⟩ := hex_cover x
    have hup : ‖hexPoint u-c‖ ≤ L+7/10 := by
      have hb := norm_sub_le_norm_sub_add_norm_sub (hexPoint u) x c
      rw [norm_sub_rev (hexPoint u) x] at hb
      linarith
    obtain ⟨y,hy,hyu⟩ := land u hup
    have heq : x = y := by
      by_contra h
      have hb := norm_sub_le_norm_sub_add_norm_sub x (hexPoint u) y
      rw [norm_sub_rev (hexPoint u) y] at hb
      linarith [sep x hx y hy h]
    exact ⟨u,heq.symm ▸ hyu⟩

end WindowAudit
