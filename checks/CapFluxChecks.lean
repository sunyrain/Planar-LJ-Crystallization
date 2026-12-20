import CapFluxExpr

noncomputable section
open PlanarLJ.Analysis
namespace PlanarLJ.Cap.Flux

namespace Expr

/-- The true branch corresponds to a nonpositive squared length deviation. -/
def poly (s : Bool) (x : Expr) :=
  if s then 1+x*(x*(100*x-15)-5) else 1+x*(4*x-5)
def lower (s : Bool) (x : Expr) :=
  if s then (26-52*x)*x^2 else 9*x^2
def cross (a b c : Expr) :=
  let h := c-a-b
  let q := a*b
  h^5-5*q*h^3+5*q^2*h
def bend (s : Bool) (t : Expr) := if s then -(numeral 27 2*t) else numeral 27 2*t

/-- Put the largest absolute deviation first. Keeping its fourth power
in the polynomial permits direct evaluation even at the origin. -/
def tri (s t u : Bool) :=
  let x := bend s X
  let y := bend t (X*Y)
  let z := bend u (X*Z)
  let a := 1+x
  let b := 1+y
  let c := 1+z
  let px := poly s x
  let py := poly t y
  let pz := poly u z
  (lower s x+lower t y+lower u z)^2 -
    (a^5*px^2+b^5*py^2+c^5*pz^2+cross a b c*px*py+
     cross b c a*py*pz+cross c a b*pz*px)

/-- In the double-ear branch, multiply by the positive fifth power of
the long edge length to eliminate the denominator of its assigned value. -/
def mix (s t v : Bool) :=
  let x := bend s X
  let y := bend t Y
  let a := 1+x
  let b := 1+y
  let r := if v then numeral 1310 3+numeral 274 3*Z else numeral 112 2+numeral 19 2*Z
  let c := r^2
  let cost := if v then numeral 1285 3 else numeral 25 1*r-numeral 22 1
  let p := poly s x
  let q := poly t y
  let M := (cost+lower s x+lower t y)^2-
    (a^5*p^2+b^5*q^2+cross a b c*p*q)
  if v then (M-1)*r^5+cross a c b*p+cross b c a*q else M

def single (l d k : ℕ) (s plus slope : Bool) :=
  let r := numeral l 3+numeral d 3*X
  let p := r^5 * poly s (r^2-1)
  let b := if slope then numeral 111 1-10*r else numeral 10284 4
  26*numeral k 0*(r-1)^2 + 9*r^8*(if plus then b+p else b-p)

/-- After clearing the denominator, the same check handles the lower
bound on the edge price used by the three multivariate estimates. -/
def guard (l d k : ℕ) (s : Bool) :=
  let r := numeral l 3+numeral d 3*X
  26*numeral k 0*(r-1)^2 - 9*r^8*lower s (r^2-1)

def middle :=
  let r := numeral 112 2+numeral 19 2*X
  104*(r-1)^2-r^8*(numeral 25 1*r-numeral 22 1)

theorem tri_ok (s t u : Bool) : (tri s t u).valid = true := by
  cases s <;> cases t <;> cases u <;> decide +kernel

theorem mix_ok (s t u : Bool) : (mix s t u).valid = true := by
  cases s <;> cases t <;> cases u <;> decide +kernel

theorem middle_ok : middle.valid = true := by decide +kernel

def singles (l d k : ℕ) (s : Bool) :=
  (single l d k s true true).valid && (single l d k s true false).valid &&
  (single l d k s false true).valid && (single l d k s false false).valid &&
  (guard l d k s).valid

theorem single_855 : singles 855 75 32 true = true := by decide +kernel
theorem single_930 : singles 930 50 36 true = true := by decide +kernel
theorem single_980 : singles 980 10 36 true = true := by decide +kernel
theorem single_990 : singles 990 10 36 true = true := by decide +kernel
theorem single_1000 : singles 1000 120 36 false = true := by decide +kernel

end Expr

/-- The bond price as a function of length, including the cutoff value. -/
def score (r : ℝ) : ℝ :=
  if r < 131/100 then (if r < 93/100 then 32 else 36) * ((r-1)^2/r^8) else Dcost

def P (t : ℝ) : ℝ :=
  if t ≤ 0 then 1+t*(t*(100*t-15)-5) else 1+t*(4*t-5)

def W (t : ℝ) : ℝ := if t ≤ 0 then (26-52*t)*t^2 else 9*t^2

def cross (a b c : ℝ) : ℝ :=
  let h := c-a-b
  let q := a*b
  h^5-5*q*h^3+5*q^2*h

theorem W_nonneg (t : ℝ) : 0 ≤ W t := by
  unfold W
  split
  · exact mul_nonneg (by linarith) (sq_nonneg _)
  · positivity

theorem score_nonneg (r : ℝ) : 0 ≤ score r := by
  unfold score Dcost
  split_ifs <;> positivity

/-- The formulas agree at zero, so either closed interval may include it. -/
def Branch (s : Bool) (x : ℝ) := if s then x ≤ 0 else 0 ≤ x

def polyAt (s : Bool) (x : ℝ) :=
  if s then 1+x*(x*(100*x-15)-5) else 1+x*(4*x-5)

def lowerAt (s : Bool) (x : ℝ) :=
  if s then (26-52*x)*x^2 else 9*x^2

theorem polyAt_eq {s : Bool} {x : ℝ} (h : Branch s x) : polyAt s x = P x := by
  cases s with
  | true => simp [polyAt,P,(show x ≤ 0 from h)]
  | false =>
    rcases (show 0 ≤ x from h).eq_or_lt with h|h
    · subst x; simp [polyAt,P]
    · simp [polyAt,P,h.not_ge]

theorem lowerAt_eq {s : Bool} {x : ℝ} (h : Branch s x) : lowerAt s x = W x := by
  cases s with
  | true => simp [lowerAt,W,(show x ≤ 0 from h)]
  | false =>
    rcases (show 0 ≤ x from h).eq_or_lt with h|h
    · subst x; simp [lowerAt,W]
    · simp [lowerAt,W,h.not_ge]

namespace Expr

@[simp]
theorem eval_poly (s : Bool) (a : Expr) (u : Point) :
    (poly s a).eval u = polyAt s (a.eval u) := by
  simp [poly,polyAt]

@[simp]
theorem eval_lower (s : Bool) (a : Expr) (u : Point) :
    (lower s a).eval u = lowerAt s (a.eval u) := by
  simp [lower,lowerAt]

@[simp]
theorem eval_cross (a b c : Expr) (u : Point) :
    (cross a b c).eval u = Flux.cross (a.eval u) (b.eval u) (c.eval u) := by
  simp [cross,Flux.cross]

end Expr

theorem parameter {l d r : ℝ} (hd : 0 < d) (hl : l ≤ r) (hr : r ≤ l+d) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, l+d*x = r := by
  refine ⟨(r-l)/d,⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_iff₀ hd).mpr (by linarith)⟩,?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  ring

def ShortBounds (r k : ℝ) :=
  |r^5*P (r^2-1)| - 26/9*(k*((r-1)^2/r^8)) ≤ min (10284/10000) (111/10-10*r) ∧
  W (r^2-1) ≤ 26/9*(k*((r-1)^2/r^8))

theorem single_bounds {l d k : ℕ} {s : Bool} (hc : Expr.singles l d k s = true)
    {r : ℝ} (h : 0 < r) (hs : Branch s (r^2-1)) (hd : 0 < (d:ℝ)/1000)
    (hl : (l:ℝ)/1000 ≤ r) (hr : r ≤ (l:ℝ)/1000+d/1000) : ShortBounds r k := by
  obtain ⟨x,hx,he⟩ := parameter hd hl hr
  have hu : Point.box ⟨x,0,0⟩ := ⟨hx,by simp,by simp⟩
  have hg : 0 < 9*r^8 := by positivity
  have hv : 26/9*((k:ℝ)*((r-1)^2/r^8)) * (9*r^8) = 26*k*(r-1)^2 := by
    field_simp
  simp only [Expr.singles,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hf⟩ := hc
  have hg' := Expr.nonneg hf hu
  norm_num [Expr.guard,he,lowerAt_eq hs] at hg'
  have aux (slope : Bool) (hp : (Expr.single l d k s true slope).valid = true)
      (hm : (Expr.single l d k s false slope).valid = true) :
      |r^5*P (r^2-1)| - 26/9*((k:ℝ)*((r-1)^2/r^8)) ≤
        (if slope then 111/10-10*r else 10284/10000) := by
    have ht := Expr.nonneg hp hu
    have ht' := Expr.nonneg hm hu
    norm_num [Expr.single,he,polyAt_eq hs] at ht ht'
    rw [show (10284/10000:ℝ) = 2571/2500 by norm_num,sub_le_iff_le_add,abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ hg).mp <;>
      linarith only [ht,ht',hv]
  refine ⟨le_min (aux false hb hd) (aux true ha hc),?_⟩
  apply (mul_le_mul_iff_left₀ hg).mp
  rw [hv]
  linarith only [hg']

theorem short_bounds {r : ℝ} (hl : 855/1000 ≤ r) (hr : r ≤ 112/100) :
    |r^5*P (r^2-1)| - 26/9*score r ≤ min (10284/10000) (111/10-10*r) ∧
    W (r^2-1) ≤ 26/9*score r := by
  have hp : 0 < r := by linarith
  rw [score,if_pos (show r < 131/100 by linarith)]
  by_cases h : r < 93/100
  · rw [if_pos h]
    exact single_bounds Expr.single_855 hp (by change r^2-1 ≤ 0; nlinarith)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  rw [if_neg h]
  by_cases h' : r ≤ 98/100
  · exact single_bounds Expr.single_930 hp (by change r^2-1 ≤ 0; nlinarith)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h'' : r ≤ 99/100
  · exact single_bounds Expr.single_980 hp (by change r^2-1 ≤ 0; nlinarith)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  by_cases h''' : r ≤ 1
  · exact single_bounds Expr.single_990 hp (by change r^2-1 ≤ 0; nlinarith)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  exact single_bounds Expr.single_1000 hp (by change 0 ≤ r^2-1; nlinarith)
    (by norm_num) (by norm_num; linarith) (by norm_num; linarith)

theorem scalar_middle {r : ℝ} (hl : 112/100 ≤ r) (hr : r ≤ 131/100) :
    5/2*r-11/5 ≤ 26/9*score r ∧ 3/5 ≤ 5/2*r-11/5 := by
  refine ⟨?_,by linarith⟩
  rw [score]
  split
  · rw [if_neg (show ¬ r < 93/100 by linarith)]
    have hp : 0 < r := by linarith
    obtain ⟨x,hx,he⟩ := parameter (by norm_num : (0:ℝ) < 19/100) hl (by linarith)
    have hu : Point.box ⟨x,0,0⟩ := ⟨hx,by simp,by simp⟩
    have hg := Expr.nonneg Expr.middle_ok hu
    norm_num at he
    norm_num [Expr.middle,he] at hg
    rw [show 26/9*(36*((r-1)^2/r^8)) = 104*(r-1)^2/r^8 by ring]
    apply (le_div_iff₀ (by positivity : 0 < r^8)).mpr
    linarith only [hg]
  · unfold Dcost
    linarith

def turn (s : Bool) (x : ℝ) := if s then -(27/100*x) else 27/100*x

@[simp]
theorem Expr.eval_bend (s : Bool) (a : Expr) (u : Point) :
    (Expr.bend s a).eval u = turn s (a.eval u) := by
  norm_num [Expr.bend,turn]

theorem chart {x m : ℝ} (h : |x| ≤ 27/100*m) :
    ∃ s t, t ∈ Set.Icc (0:ℝ) 1 ∧ Branch s x ∧ turn s (m*t) = x := by
  obtain ⟨t,ht,he⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, 27/100*(m*t) = |x| := by
    rcases (le_trans (abs_nonneg x) h).eq_or_lt with he|he
    · exact ⟨0,by simp,by rw [mul_zero,mul_zero]; exact le_antisymm (abs_nonneg x) (h.trans he.ge)⟩
    obtain ⟨t,ht,he⟩ := parameter he (abs_nonneg x) (by linarith)
    exact ⟨t,ht,by rwa [zero_add,mul_assoc] at he⟩
  rcases le_total x 0 with hs|hs
  · exact ⟨true,t,ht,hs,by simp [turn,he,abs_of_nonpos hs]⟩
  · exact ⟨false,t,ht,hs,by simp [turn,he,abs_of_nonneg hs]⟩

theorem chart_one {x : ℝ} (h : |x| ≤ 27/100) :
    ∃ s t, t ∈ Set.Icc (0:ℝ) 1 ∧ Branch s x ∧ turn s t = x ∧ |x| = 27/100*t := by
  obtain ⟨s,t,ht,hs,he⟩ := chart (show |x| ≤ 27/100*1 by simpa)
  rw [one_mul] at he
  refine ⟨s,t,ht,hs,he,?_⟩
  rw [← he]
  have hp : 0 ≤ 27/100*t := mul_nonneg (by norm_num) ht.1
  cases s <;> simp [turn,abs_of_nonneg hp]

def pairValue (x y r : ℝ) :=
  (1+x)^5*P x^2+(1+y)^5*P y^2+cross (1+x) (1+y) (r^2)*P x*P y

def tripleValue (x y z : ℝ) :=
  (1+x)^5*P x^2+(1+y)^5*P y^2+(1+z)^5*P z^2+
    cross (1+x) (1+y) (1+z)*P x*P y+cross (1+y) (1+z) (1+x)*P y*P z+
    cross (1+z) (1+x) (1+y)*P z*P x

theorem tri_ordered {x y z : ℝ} (hx : |x| ≤ 27/100) (hy : |y| ≤ |x|) (hz : |z| ≤ |x|) :
    tripleValue x y z ≤ (W x + W y + W z)^2 := by
  obtain ⟨s,a,ha,hs,he,he'⟩ := chart_one hx
  rw [he'] at hy hz
  obtain ⟨t,b,hb,ht,hf⟩ := chart hy
  obtain ⟨v,c,hc,hv,hg⟩ := chart hz
  have hu : Point.box ⟨a,b,c⟩ := ⟨ha,hb,hc⟩
  have hk := Expr.nonneg (Expr.tri_ok s t v) hu
  simpa [Expr.tri,he,hf,hg,polyAt_eq hs,polyAt_eq ht,polyAt_eq hv,
    lowerAt_eq hs,lowerAt_eq ht,lowerAt_eq hv,tripleValue] using hk

theorem mixed_middle {x y r : ℝ} (hx : |x| ≤ 27/100) (hy : |y| ≤ 27/100)
    (hl : 112/100 ≤ r) (hr : r ≤ 131/100) :
    pairValue x y r ≤ (5/2*r-11/5 + W x + W y)^2 := by
  obtain ⟨s,a,ha,hs,he,_⟩ := chart_one hx
  obtain ⟨t,b,hb,ht,hf,_⟩ := chart_one hy
  obtain ⟨c,hc,hg⟩ := parameter (by norm_num : (0:ℝ) < 19/100) hl (by linarith)
  have hu : Point.box ⟨a,b,c⟩ := ⟨ha,hb,hc⟩
  have hk := Expr.nonneg (Expr.mix_ok s t false) hu
  norm_num at hg
  norm_num [Expr.mix,he,hf,hg,polyAt_eq hs,polyAt_eq ht,lowerAt_eq hs,lowerAt_eq ht] at hk
  exact hk

theorem mixed_ear {x y r : ℝ} (hx : |x| ≤ 27/100) (hy : |y| ≤ 27/100)
    (hl : 131/100 ≤ r) (hr : r ≤ 1584/1000) :
    0 ≤ ((257/200 + W x + W y)^2 - pairValue x y r - 1)*r^5+
      cross (1+x) (r^2) (1+y)*P x+cross (1+y) (r^2) (1+x)*P y := by
  obtain ⟨s,a,ha,hs,he,_⟩ := chart_one hx
  obtain ⟨t,b,hb,ht,hf,_⟩ := chart_one hy
  obtain ⟨c,hc,hg⟩ := parameter (by norm_num : (0:ℝ) < 274/1000) hl (by linarith)
  have hu : Point.box ⟨a,b,c⟩ := ⟨ha,hb,hc⟩
  have hk := Expr.nonneg (Expr.mix_ok s t true) hu
  norm_num at hg
  norm_num [Expr.mix,he,hf,hg,polyAt_eq hs,polyAt_eq ht,lowerAt_eq hs,lowerAt_eq ht] at hk
  exact hk

end PlanarLJ.Cap.Flux
