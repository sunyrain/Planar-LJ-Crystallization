import SpecSigns
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {B : Bulk ℝ} {κ : ℝ} {f : ℝ → ℝ}

def weight (s : ℝ) := s^4*(1+√s)^2

def ValueTests (f : ℝ → ℝ) (κ : ℝ) (xs : List Band) : Prop :=
  ∀ i ∈ xs, ∀ r ∈ i.rows, 0 < r.lo ∧ ∃ q : ℝ, 0 ≤ q ∧
    Taylor f r (Real.exp (κ*r.hi)*q) ∧
    r.lower ≤ q*r.lo^4 - 36*(max |√r.lo-1| |√r.hi-1|)^2

def OverlapTests (f : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ i ∈ outerRows, ∀ r ∈ i.rows, r.hi ≤ 2 ∧ ∃ q : ℝ, 0 ≤ q ∧
    Taylor f r (Real.exp (κ*r.hi)*q) ∧
    r.lower ≤ q-Dcost+penal Real.sqrt (r.hi/2)

def JetTests (f : ℝ → ℝ) (κ : ℝ) : Prop :=
  f 1 = 0 ∧ deriv f 1 = 0 ∧
  (∀ t ∈ Set.Icc (998001/1000000:ℝ) (1002001/1000000), Twice f t) ∧
  ∀ i ∈ jetRows, ∀ r ∈ i.rows, 0 < r.lo ∧ ∃ q : ℝ, 0 ≤ q ∧
    Taylor (deriv (deriv f)) r (Real.exp (κ*r.hi)*q) ∧
    r.lower ≤ q/2*weight r.lo - 36

private theorem drop_exp {q s : ℝ} {r : Row} (hk : 0 ≤ κ) (hq : 0 ≤ q)
    (h : Taylor f r (Real.exp (κ*r.hi)*q)) (hs : s ∈ Set.Icc r.lo r.hi) :
    Real.exp (κ*s)*q ≤ f s :=
  le_trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hk)) hq) (taylor_lower h hs)

theorem value_test {xs : List Band} {a b : ℕ} (hx : bands a b xs = true)
    (hab : a < b) (hk : 0 ≤ κ) (hv : ValueTests f κ xs)
    {s : ℝ} (hs : s ∈ Set.Icc (tick a) (tick b)) :
    Real.exp (κ*s)*(36*penal Real.sqrt s) ≤ f s := by
  obtain ⟨i,hi,r,hr,hp,ht⟩ := in_rows hx hab hs
  obtain ⟨hl,q,hq,hf,he⟩ := hv i hi r hr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (drop_exp hk hq hf ht)
  have hpos := hl.trans_le ht.1
  rw [penal,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < s^4)]
  have h := sq_ends (n := 1) (show √s ∈ Set.Icc (√r.lo) (√r.hi) from
    ⟨Real.sqrt_le_sqrt ht.1,Real.sqrt_le_sqrt ht.2⟩)
  linarith only [he,hp,h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le ht.1 4) hq]

theorem overlap_test (hk : 0 ≤ κ) (hv : OverlapTests f κ)
    {s : ℝ} (hs : (12091/10000:ℝ)^2 ≤ s) (hs' : s ≤ (131/100:ℝ)^2) :
    Real.exp (κ*s)*(Dcost-penal Real.sqrt (s/2)) ≤ f s := by
  obtain ⟨i,hi,r,hr,hp,ht⟩ := in_rows outerRows_checked (by decide)
    (s := s) (by norm_num [tick,Set.mem_Icc]; constructor <;> linarith)
  obtain ⟨hu,q,hq,hf,he⟩ := hv i hi r hr
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (drop_exp hk hq hf ht)
  have h := penalDown realField (show 0 < s/2 by linarith)
    (show s/2 ≤ r.hi/2 by linarith [ht.2]) (by linarith)
  linarith

/-- A two-point exponential inequality replaces logarithmic differentiation.
It also applies when κ is only known to lie in [0,2]. -/
theorem weight_gain (hk : 0 ≤ κ) (hk' : κ ≤ 2)
    {l s a : ℝ} (hl : 0 < l) (hls : l ≤ s) (hs : s ≤ 2) (ha : l ≤ a) :
    Real.exp (κ*s) * weight l ≤ Real.exp (κ*a) * weight s := by
  have hs0 := hl.trans_le hls
  have he : Real.exp (κ*s) * l^4 ≤ Real.exp (κ*l) * s^4 := by
    have h : l/s ≤ Real.exp (κ*(l-s)/4) := by
      apply le_trans _ (Real.add_one_le_exp _)
      rw [div_le_iff₀ hs0]
      have h1 : κ*s ≤ 4 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hls) (sub_nonneg.mpr h1)]
    have h' := pow_le_pow_left₀ (by positivity) h 4
    rw [div_pow,← Real.exp_nat_mul,show (4:ℕ)*(κ*(l-s)/4) = κ*l - κ*s by push_cast; ring,
      Real.exp_sub] at h'
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h'
    linarith only [h']
  unfold weight
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul (he.trans ?_) ?_ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hk))
      (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt hls) 1) _

private theorem jet_path {s t : ℝ} (hs : s ∈ Set.Icc (998001/1000000:ℝ) (1002001/1000000))
    (ht : t ∈ Set.uIcc 1 s) :
    ∃ i ∈ jetRows, ∃ r ∈ i.rows, 0 < r.lower ∧ t ∈ Set.Icc r.lo r.hi ∧ r.lo ≤ s := by
  rcases le_total s 1 with h|h
  · rw [Set.uIcc_of_ge h] at ht
    let r : Row := ⟨817562419200,819200819200,4673224633228109⟩
    have hm : ∃ i ∈ jetRows, r ∈ i.rows := by
      exact ⟨_,List.mem_cons_self,List.mem_cons_self⟩
    obtain ⟨i,hi,hr⟩ := hm
    refine ⟨i,hi,r,hr,?_⟩
    norm_num [r,Row.lower,Row.lo,Row.hi,tick,Set.mem_Icc]
    grind
  · rw [Set.uIcc_of_le h] at ht
    obtain ⟨i,hi,r,hr,hp,h'⟩ := in_rows jetRows_checked (by decide)
      (s := t) (by norm_num [tick,Set.mem_Icc]; constructor <;> linarith [ht.1,ht.2,hs.2])
    exact ⟨i,hi,r,hr,hp,h',h'.1.trans ht.2⟩

theorem jet_test (hk : 0 ≤ κ) (hk' : κ ≤ 2) (hj : JetTests f κ)
    {s : ℝ} (hs : s ∈ Set.Icc (998001/1000000:ℝ) (1002001/1000000)) :
    Real.exp (κ*s)*(36*penal Real.sqrt s) ≤ f s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have hw : 0 < weight s := by unfold weight; positivity
  let m := 36*Real.exp (κ*s)/weight s
  have hsub := Set.uIcc_subset_Icc
    (show 1 ∈ Set.Icc (998001/1000000:ℝ) (1002001/1000000) by norm_num) hs
  have h : Bend f (deriv f) 1 s m := by
    refine ⟨hj.1,hj.2.1,fun t ht => (hj.2.2.1 t (hsub ht)).1,?_⟩
    intro t ht
    obtain ⟨i,hi,r,hr,hp,htr,hrs⟩ := jet_path hs ht
    obtain ⟨hl,q,hq,hf,he⟩ := hj.2.2.2 i hi r hr
    refine ⟨_,(hj.2.2.1 t (hsub ht)).2,?_⟩
    have hg := weight_gain hk hk' hl hrs (by linarith [hs.2]) (htr.1.trans htr.2)
    unfold m
    rw [← mul_div_assoc,div_le_iff₀ hw]
    have hl' : 0 < weight r.lo := by unfold weight; positivity
    apply le_of_mul_le_mul_left _ hl'
    have hq' : 72 ≤ q*weight r.lo := by linarith only [hp,he]
    have hz := mul_le_mul_of_nonneg_left hq' (Real.exp_pos (κ*s)).le
    have h0 : 72*Real.exp (κ*s) ≤ deriv (deriv f) t * weight s := by
      linarith only [hz,mul_le_mul_of_nonneg_right hg hq,
        mul_le_mul_of_nonneg_right (taylor_lower hf htr) hw.le]
    linarith only [mul_le_mul_of_nonneg_left h0 hl'.le]
  have he : s-1 = (1+√s)*(√s-1) := by nlinarith [Real.sq_sqrt hs0.le]
  apply le_trans _ (bend_lower h)
  unfold m penal weight
  rw [he]
  have hne : 0 < 1+√s := by positivity
  apply le_of_eq
  field_simp

theorem short_test (hk : 0 ≤ κ) (hk' : κ ≤ 2)
    (hl : ValueTests f κ leftRows) (hj : JetTests f κ) (hr : ValueTests f κ rightRows)
    {s : ℝ} (hs : (855/1000:ℝ)^2 ≤ s) (hs' : s ≤ (131/100:ℝ)^2) :
    Real.exp (κ*s)*(36*penal Real.sqrt s) ≤ f s := by
  rcases le_total s (998001/1000000) with h|h
  · exact value_test leftRows_checked (by decide) hk hl
      (by norm_num [tick,Set.mem_Icc]; constructor <;> linarith)
  rcases le_total s (1002001/1000000) with h'|h'
  · exact jet_test hk hk' hj ⟨h,h'⟩
  · exact value_test rightRows_checked (by decide) hk hr
      (by norm_num [tick,Set.mem_Icc]; constructor <;> linarith)

end PlanarLJ.Spectral
