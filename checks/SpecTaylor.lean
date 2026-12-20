import SpecCover
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def Row.mid (r : Row) := (r.lo+r.hi)/2
def Row.rad (r : Row) := (r.hi-r.lo)/2

/-- The residual is either bounded directly or vanishes to first order
at an exact node after subtracting the affine part from the finite model.
The curvature bound must hold along the full segment to the node. -/
inductive Error (f p : ℝ → ℝ) (r : Row) (E : ℝ) : Prop where
  | uniform (h : ∀ s ∈ Set.Icc r.lo r.hi, |f s - p s| ≤ E)
  | anchor (d : ℝ → ℝ) (n m : ℝ) (hm : 0 ≤ m)
      (jet : ∀ s ∈ Set.Icc r.lo r.hi, Bend (fun t => f t - p t) d n s (-m/2))
      (budget : m/2 * (max |r.lo-n| |r.hi-n|)^2 ≤ E)

theorem sq_ends {a b n s : ℝ} (h : s ∈ Set.Icc a b) :
    (s-n)^2 ≤ (max |a-n| |b-n|)^2 := by
  rw [← sq_abs (s-n)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_le]
  constructor
  · linarith [h.1,neg_le_abs (a-n),le_max_left |a-n| |b-n|]
  · linarith [h.2,le_abs_self (b-n),le_max_right |a-n| |b-n|]

theorem error_lower {f p : ℝ → ℝ} {r : Row} {s E : ℝ}
    (h : Error f p r E) (hs : s ∈ Set.Icc r.lo r.hi) : p s - E ≤ f s := by
  cases h with
  | uniform hh => linarith [(abs_le.mp (hh s hs)).1]
  | anchor d n m hm h' he =>
    have hb := bend_lower (h' s hs)
    linarith only [he,hb,mul_le_mul_of_nonneg_left (sq_ends (n := n) hs) (by positivity : 0 ≤ m/2)]

/-- Third-order envelope for the finite piece only. -/
structure Jet (p g h : ℝ → ℝ) (r : Row) (B : ℝ) : Prop where
  pos : 0 ≤ B
  val : ∀ t ∈ Set.Icc r.lo r.hi, HasDerivAt p (g t) t
  slope : ∀ t ∈ Set.Icc r.lo r.hi, HasDerivAt g (h t) t
  curve : ∀ t ∈ Set.Icc r.lo r.hi, ∃ v, HasDerivAt h v t ∧ |v| ≤ B

def lower (p g h : ℝ → ℝ) (r : Row) (B E : ℝ) :=
  p r.mid - r.rad*|g r.mid| + r.rad^2/2*min 0 (h r.mid) - r.rad^3/6*B - E

def Taylor (f : ℝ → ℝ) (r : Row) (v : ℝ) : Prop :=
  ∃ p g h B E, Jet p g h r B ∧ Error f p r E ∧ v ≤ lower p g h r B E

private theorem cubic {p g h : ℝ → ℝ} {r : Row} {B s : ℝ}
    (a : Jet p g h r B) (hs : s ∈ Set.Icc r.lo r.hi) :
    p r.mid + (s-r.mid)*g r.mid + (s-r.mid)^2/2*h r.mid -
      r.rad^3/6*B ≤ p s := by
  let c := r.mid
  have hc : c ∈ Set.Icc r.lo r.hi := by
    unfold c Row.mid
    constructor <;> linarith [hs.1,hs.2]
  have hs' := Set.uIcc_subset_Icc hc hs
  have hh : |s-c| ≤ r.rad := by
    unfold c Row.mid Row.rad
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  let k := if c ≤ s then -B else B
  let q := fun t => h t - k*(t-c)
  have hd (t) (ht : t ∈ Set.uIcc c s) :
      ∃ v, HasDerivAt q (v-k) t ∧ |v| ≤ B := by
    obtain ⟨v,hv,hv'⟩ := a.curve t (hs' ht)
    exact ⟨v,by simpa only [mul_one] using hv.sub (((hasDerivAt_id' t).sub_const c).const_mul k),hv'⟩
  have hq (t) (ht : t ∈ Set.uIcc c s) : q c ≤ q t := by
    by_cases hcs : c ≤ s
    · apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (f := q) _ _ _
        (show c ∈ Set.uIcc c s from Set.left_mem_uIcc) ht
      · rw [Set.uIcc_of_le hcs] at ht; exact ht.1
      · intro x hx
        obtain ⟨_,d,_⟩ := hd x hx
        exact d.continuousAt.continuousWithinAt
      · intro x hx
        obtain ⟨_,d,_⟩ := hd x (interior_subset hx)
        exact d.differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨v,d,e⟩ := hd x (interior_subset hx)
        rw [d.deriv,show k = -B from if_pos hcs]
        linarith [(abs_le.mp e).1]
    · apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (f := q) _ _ _ ht
        (show c ∈ Set.uIcc c s from Set.left_mem_uIcc)
      · rw [Set.uIcc_of_ge (le_of_not_ge hcs)] at ht; exact ht.2
      · intro x hx
        obtain ⟨_,d,_⟩ := hd x hx
        exact d.continuousAt.continuousWithinAt
      · intro x hx
        obtain ⟨_,d,_⟩ := hd x (interior_subset hx)
        exact d.differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨v,d,e⟩ := hd x (interior_subset hx)
        rw [d.deriv,show k = B from if_neg hcs]
        linarith [(abs_le.mp e).2]
  let F := fun t => p t - p c - g c*(t-c) - (h c/2)*(t-c)^2 - (k/6)*(t-c)^3
  let G := fun t => g t - g c - h c*(t-c) - (k/2)*(t-c)^2
  have hb : Bend F G c s 0 := by
    refine ⟨by simp [F],by simp [G],?_,?_⟩
    · intro t ht
      have d := (hasDerivAt_id' t).sub_const c
      convert ((((a.val t (hs' ht)).sub_const (p c)).sub (d.const_mul (g c))).sub
        ((d.pow 2).const_mul (h c/2))).sub ((d.pow 3).const_mul (k/6)) using 1
      unfold G
      ring
    · intro t ht
      have d := (hasDerivAt_id' t).sub_const c
      refine ⟨_,(((a.slope t (hs' ht)).sub_const (g c)).sub (d.const_mul (h c))).sub
        ((d.pow 2).const_mul (k/2)),?_⟩
      have h' := hq t ht
      unfold q at h'
      norm_num
      linarith
  have hk : |k| = B := by unfold k; split <;> simp [abs_of_nonneg a.pos]
  have hle : |k*(s-c)^3| ≤ B*r.rad^3 := by
    rw [abs_mul,hk,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh _) a.pos
  have h' := bend_lower hb
  unfold F c at h'
  unfold c at hle
  linarith only [h',(abs_le.mp hle).1]

theorem taylor_lower {r : Row} {f : ℝ → ℝ} {s v : ℝ} (h : Taylor f r v)
    (hs : s ∈ Set.Icc r.lo r.hi) : v ≤ f s := by
  obtain ⟨p,g,k,B,E,hp,he,hv⟩ := h
  have hh : |s-r.mid| ≤ r.rad := by
    unfold Row.mid Row.rad
    rw [abs_le]
    constructor <;> linarith [hs.1,hs.2]
  have h₁ : |(s-r.mid)*g r.mid| ≤ r.rad*|g r.mid| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have h₂ : r.rad^2 * min 0 (k r.mid) ≤ (s-r.mid)^2*k r.mid := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (min_le_right 0 (k r.mid)) (sq_nonneg (s-r.mid)))
    apply mul_le_mul_of_nonpos_right _ (min_le_left _ _)
    rw [← sq_abs (s-r.mid)]
    exact pow_le_pow_left₀ (abs_nonneg _) hh _
  unfold lower at hv
  linarith only [hv,cubic hp hs,error_lower he hs,(abs_le.mp h₁).1,h₂]

end PlanarLJ.Spectral
