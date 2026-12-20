import CapRimNew

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical

variable {B : Bulk ℝ} {ν : Pt} {Y : Layer} {E : Set Pt} {C : Cell B ν}
variable {n : ℕ} {P : Fin n → Panel} {v : Fin n → Pt}

def old (Y : Layer) (E : Set Pt) := Y.X.toFinset.filter fun x => Y.point x ∈ E

theorem cut_sum (Y : Layer) (B : Bulk ℝ) (U : ℝ → Set Pt) (s : ℝ) :
    cutCost Y B U s = Y.ε * ∑ x ∈ old Y (U s), rowDelta B Y.X x := by
  rw [cutCost,Layer.testEnergy,vsum_finset Y.sep.1,old,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : Y.point x ∈ U s <;> simp [Set.indicator,h,rowDelta]

def band (P : Fin n → Panel) (q : Fin n → Pt → Pt) :=
  Finset.univ.biUnion fun i => (P i).placed (q i)

/-- A geometric record of one actual splice. Each site is an old row,
a row in a central strip, or a remaining row. Setting depth to zero
on the last class allows a missing neighbour at an end or corner. -/
structure Join (Y : Layer) (E : Set Pt) (C : Cell B ν)
    (P : Fin n → Panel) (v : Fin n → Pt) where
  A : Frame
  q : Fin n → Pt → Pt
  depth : Pt → ℕ
  inside : ∀ x ∈ old Y E, A.place x ∈ C.X
  same : ∀ x ∈ old Y E, Retained C A Y x (depth (A.place x))
  core : ∀ i, (P i).Match C (v i) (q i) depth
  disjoint : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
    (fun i => (P i).placed (q i))
  apart : Disjoint ((old Y E).image A.place) (band P q)
  rest : ∀ x ∈ C.X, x ∉ (old Y E).image A.place → x ∉ band P q → Regular C x (depth x)

namespace Join

variable (J : Join Y E C P v)

def net (k : ℕ) (x : Pt) := cellRow B ν C.l C.X k x - cost (J.depth x)

theorem old_total (hb : B.correct) :
    ∀ᶠ k in atTop, ∑ x ∈ (old Y E).image J.A.place, J.net k x ≤
      ∑ x ∈ old Y E, rowDelta B Y.X x := by
  have h : ∀ᶠ k in atTop, ∀ x ∈ old Y E,
      J.net k (J.A.place x) ≤ rowDelta B Y.X x := by
    apply (Finset.eventually_all _).mpr
    intro x hx
    have hx' := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
    filter_upwards [retained_row hb (J.same x hx) hx' (J.inside x hx)] with k hk
    exact sub_le_iff_le_add.mpr hk
  filter_upwards [h] with k hk
  rw [Finset.sum_image J.A.inj.injOn]
  exact Finset.sum_le_sum hk

theorem band_total (hb : B.correct) (hv : ∀ i, dot ((P i).force B) (v i) ≤ 0) :
    ∀ᶠ k in atTop, ∑ x ∈ band P J.q, J.net k x ≤ 0 := by
  have h : ∀ᶠ k in atTop, ∀ i, ∑ x ∈ (P i).placed (J.q i), J.net k x ≤ 0 :=
    eventually_all.mpr (fun i => Panel.panel_bound hb (J.core i) (hv i))
  filter_upwards [h] with k hk
  rw [band,Finset.sum_biUnion J.disjoint]
  exact Finset.sum_nonpos (fun i _ => hk i)

theorem partial_bound (hb : B.correct) (hv : ∀ i, dot ((P i).force B) (v i) ≤ 0) :
    ∀ᶠ k in atTop, cellPartial B ν C.l C.X k ≤
      (∑ x ∈ old Y E, rowDelta B Y.X x) + ∑ x ∈ C.X.toFinset, cost (J.depth x) := by
  let Z := (old Y E).image J.A.place ∪ band P J.q
  have hs : Z ⊆ C.X.toFinset := by
    intro x hx
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact J.inside y hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    exact (J.core i).inside p hp
  have hr : ∀ᶠ k in atTop, ∀ x ∈ C.X.toFinset \ Z, J.net k x ≤ 0 := by
    apply (Finset.eventually_all _).mpr
    intro x hx
    obtain ⟨hx,ho⟩ := Finset.mem_sdiff.mp hx
    have hc := List.mem_toFinset.mp hx
    have h := J.rest x hc (fun h => ho (Finset.mem_union_left _ h))
      (fun h => ho (Finset.mem_union_right _ h))
    filter_upwards [regular_row hb hc h] with k hk
    exact sub_nonpos.mpr hk
  filter_upwards [J.old_total hb,J.band_total hb hv,hr] with k ho hq hr
  have he : cellPartial B ν C.l C.X k = ∑ x ∈ C.X.toFinset, cellRow B ν C.l C.X k x :=
    vsum_finset C.ok.1 _
  rw [he,← sub_le_iff_le_add,← Finset.sum_sub_distrib]
  change ∑ x ∈ C.X.toFinset, J.net k x ≤ _
  rw [← Finset.sum_sdiff hs,Finset.sum_union J.apart]
  exact add_le_of_nonpos_of_le (Finset.sum_nonpos hr) (add_le_of_le_of_nonpos ho hq)

theorem patch (hb : B.correct) (hu : unit ν) (hv : ∀ i, dot ((P i).force B) (v i) ≤ 0) :
    ∃ p : Patch B ν, p.l = C.l ∧ p.q ≤
      (∑ x ∈ old Y E, rowDelta B Y.X x) + ∑ x ∈ C.X.toFinset, cost (J.depth x) := by
  obtain ⟨q,hq⟩ := cellLimit realField hb hu C.pos C.ok
  exact ⟨⟨C.l,C.X,q,C.pos,C.ok,hq⟩,rfl,le_of_tendsto (limit_iff.mp hq) (J.partial_bound hb hv)⟩

end Join

end

section
/-- At depth zero pay for exceptions, at depth m for shallow matched
sites. Deeper layers contribute at most `shell` sites each. Near the
phase line there can also be `edge` sites at every depth. -/
structure Count where
  m : ℕ
  bad : ℝ
  shallow : ℝ
  shell : ℝ
  edge : ℝ
  shell_nonneg : 0 ≤ shell
  edge_nonneg : 0 ≤ edge

namespace Count

variable (Q : Count)

def allowance (j : ℕ) :=
  (if 0 = j then Q.bad else 0) + (if Q.m = j then Q.shallow else 0) +
  (if Q.m ≤ j then Q.shell else 0) + Q.edge

def Covers (S : Finset Pt) (depth : Pt → ℕ) :=
  ∀ j, ((S.filter fun x => depth x = j).card:ℝ) ≤ Q.allowance j

def amount :=
  1000000 * (Q.bad*unitCost 0 + Q.shallow*unitCost Q.m + Q.shell/(Q.m+1) + Q.edge)

theorem sum_tail {m n : ℕ} (h : m ≤ n) :
    (∑ j ∈ Finset.Ico m n, unitCost j) ≤ 1/((m:ℝ)+1) := by
  let f := fun j : ℕ => -(1/((j:ℝ)+1))
  have he (j : ℕ) : unitCost j = f (j+1) - f j := by
    simp only [unitCost,f,Nat.cast_add,Nat.cast_one]
    rw [show (j:ℝ)+1+1 = j+2 by ring]
    field_simp
    ring
  simp_rw [he]
  rw [Finset.sum_Ico_sub f h]
  dsimp only [f]
  linarith only [show 0 ≤ 1/((n:ℝ)+1) by positivity]

theorem charge {n : ℕ} (hn : Q.m < n) :
    1000000*(∑ j ∈ Finset.range n, Q.allowance j * unitCost j) ≤ Q.amount := by
  have h₀ := Finset.mem_range.mpr (show 0 < n by omega)
  have hm := Finset.mem_range.mpr hn
  have hi : (Finset.range n).filter (fun i => Q.m ≤ i) = Finset.Ico Q.m n := by
    ext i
    simp [and_comm]
  have he : (∑ j ∈ Finset.range n, unitCost j) ≤ 1 := by
    simpa using sum_tail (Nat.zero_le n)
  unfold allowance amount
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq_of_mem _ _ _ h₀,Finset.sum_ite_eq_of_mem _ _ _ hm,
    ← Finset.sum_filter,hi,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (sum_tail hn.le) Q.shell_nonneg
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left he Q.edge_nonneg

theorem total {S : Finset Pt} {depth : Pt → ℕ} (h : Q.Covers S depth) :
    (∑ x ∈ S, cost (depth x)) ≤ Q.amount := by
  let n := max (S.sup depth) Q.m + 1
  have he (x) (hx : x ∈ S) : depth x ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup hx).trans (le_max_left _ _)))
  simp only [cost,← Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to he]
  apply le_trans _ (Q.charge (n:=n) (by unfold n; omega))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j _
  have ha : (∑ x ∈ S with depth x = j, unitCost (depth x)) =
      ((S.filter fun x => depth x = j).card:ℝ)*unitCost j := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl (fun x hx => congrArg unitCost (Finset.mem_filter.mp hx).2)
  rw [ha]
  exact mul_le_mul_of_nonneg_right (h j) (by unfold unitCost; positivity)

end Count

end

section
variable {B : Bulk ℝ} {Z : Layer} {Y : ℕ → Layer} {w : Window} {Q : Count}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℝ → Set Pt}

/-- All premises concern positions, depth counts and the cell side. The
central sets are specified before choosing the lattice representatives. -/
def Splice (B : Bulk ℝ) (Z : Layer) (E : Set Pt) (w : Window) (Q : Count) :=
  ∃ n, ∃ P : Fin n → Panel, ∀ v : Fin n → Pt,
    (∀ i, Represents B.b (P i).shift (v i)) →
    ∃ C : Cell B w.ν, ∃ J : Join Z E C P v,
      w.r ≤ Z.ε*C.l ∧ Q.Covers C.X.toFinset J.depth

theorem replacement (hb : B.correct) {s : ℝ} (hg : Splice B Z (U s) w Q) :
    ∃ p : Patch B w.ν, w.r ≤ Z.ε*p.l ∧ Z.ε*p.q ≤ cutCost Z B U s + Z.ε*Q.amount := by
  obtain ⟨n,P,h⟩ := hg
  choose v hv using fun i => representative hb (P i).shift ((P i).force B)
  obtain ⟨C,J,hl,hc⟩ := h v (fun i => (hv i).1)
  obtain ⟨p,he,hp⟩ := J.patch hb w.normal (fun i => (hv i).2)
  refine ⟨p,by rwa [he],?_⟩
  rw [cut_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (hp.trans (add_le_add le_rfl (Q.total hc))) Z.pos.le

theorem fits_of_splices (hb : B.correct) (hm : ∀ x, MeasurableSet {s | x ∈ U s})
    (hw : ∀ x, μ.real {s | x ∈ U s} = w.weight x)
    (hg : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ err : ℝ → ℝ,
      Integrable err μ ∧ (∫ s, err s ∂μ) ≤ w.slack + d ∧
      ∀ᵐ s ∂μ, ∃ Q : Count, Splice B (Y j) (U s) w Q ∧ (Y j).ε*Q.amount ≤ err s) :
    Fits B Y w := by
  apply fits_of_mean hm hw
  intro d hd
  filter_upwards [hg d hd] with j hj
  obtain ⟨err,hi,he,h⟩ := hj
  refine ⟨err,hi,he,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨Q,hQ,hbnd⟩ := hs
  obtain ⟨p,hl,hp⟩ := replacement hb (U:=U) hQ
  exact ⟨p,hl,hp.trans (add_le_add le_rfl hbnd)⟩

/-- Natural shell counts for t comparable to m+1 and pieces of length
t³. R is the inner side and b the failed length, both microscopic. -/
def profile (m : ℕ) {K R : ℝ} (hK : 0 < K) (hR : 0 < R) (b : ℝ) : Count where
  m := m
  bad := K*((m+1)*b + ((m:ℝ)+1)^4 + R/((m:ℝ)+1))
  shallow := K*R*(m+1)
  shell := K*R
  edge := K*√R
  shell_nonneg := by positivity
  edge_nonneg := by positivity

theorem profile_cost (m : ℕ) {K R : ℝ} (hK : 0 < K) (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    (profile m hK hR b).amount ≤
      1000000*K*(((m:ℝ)+1)*b + ((m:ℝ)+1)^4 + 3*R/(m+1) + √R) := by
  let t := (m:ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t*unitCost m ≤ 1/t := by
    unfold unitCost t
    field_simp
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ K*R by positivity)
  have h₃ : 0 ≤ K*(t*b+t^4+R/t) := by positivity
  have he : unitCost 0 = 1/2 := by norm_num [unitCost]
  simp only [Count.amount,profile,he]
  unfold t at h₂ h₃
  simp only [div_eq_mul_inv] at h₂ h₃ ⊢
  linarith only [h₂,h₃]

end

section
variable {B : Bulk ℝ} {Y : ℕ → Layer} {w : Window} {K A : ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℝ → Set Pt}

def residual (K : ℝ) (m : ℕ) (r ε : ℝ) :=
  1000000*K*(((m:ℝ)+1)^4 * ε + √(r*ε))

theorem scaled_cost (m : ℕ) (hK : 0 < K) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    {b : ℝ} (hb : 0 ≤ b) :
    ε*(profile m hK (div_pos hr he) b).amount ≤
      1000000*K*((m+1)*(ε*b)+3*r/(m+1)) + residual K m r ε := by
  apply (mul_le_mul_of_nonneg_left (profile_cost m hK (div_pos hr he) hb) he.le).trans
  have hs : √(r*ε) = ε*√(r/ε) := by
    rw [show r*ε = ε^2*(r/ε) by field_simp,Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq he.le]
  rw [residual,hs]
  exact le_of_eq (by field_simp; ring)

theorem residual_zero (K : ℝ) (m : ℕ) (r : ℝ)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) :
    Tendsto (fun j => residual K m r (Y j).ε) atTop (𝓝 0) := by
  simpa only [mul_zero,Real.sqrt_zero,add_zero] using
    ((he.const_mul (((m:ℝ)+1)^4)).add (he.const_mul r).sqrt).const_mul (1000000*K)

/-- A bound on the mean length of failed pieces is the only averaged
input. All other errors are uniform in the cut. In particular no
measurable choice of splices, translations or matchings is needed. -/
def Geometry (B : Bulk ℝ) (Y : ℕ → Layer) (w : Window) (μ : Measure ℝ)
    (U : ℝ → Set Pt) (m : ℕ) (hK : 0 < K) (A : ℝ) :=
  ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ b : ℝ → ℝ,
    Integrable b μ ∧ (Y j).ε * (∫ s, b s ∂μ) ≤ A+d ∧
    ∀ᵐ s ∂μ, 0 ≤ b s ∧ Splice B (Y j) (U s) w (profile m hK (div_pos w.pos (Y j).pos) (b s))

theorem fits_of_profiles (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (hm : ∀ x, MeasurableSet {s | x ∈ U s})
    (hw : ∀ x, μ.real {s | x ∈ U s} = w.weight x)
    {m : ℕ} {hK : 0 < K} (hg : Geometry B Y w μ U m hK A)
    (hs : 1000000*K*((m+1)*A+3*w.r/(m+1)) ≤ w.slack) : Fits B Y w := by
  apply fits_of_splices hb hm hw
  intro d hd
  let t := (m:ℝ)+1
  let c := 1000000*K
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [hg (d/2/(c*t)) (by positivity),
    (residual_zero K m w.r he).eventually (gt_mem_nhds (half_pos hd))] with j hj hr
  obtain ⟨b,hi,hbnd,h⟩ := hj
  let u := residual K m w.r (Y j).ε
  let f := fun s => c*(t*((Y j).ε*b s)+3*w.r/t)
  have hf : Integrable f μ :=
    (((hi.const_mul _).const_mul _).add (integrable_const _)).const_mul _
  refine ⟨fun s => f s + u,hf.add (integrable_const _),?_,?_⟩
  · rw [integral_add hf (integrable_const u),integral_const,measureReal_univ_eq_one,one_smul]
    unfold f
    rw [integral_const_mul,integral_add ((hi.const_mul _).const_mul _) (integrable_const _),
      integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    have hh := mul_le_mul_of_nonneg_left hbnd (mul_pos hc ht).le
    rw [mul_add (c*t) A,mul_div_cancel₀ _ (mul_pos hc ht).ne'] at hh
    change c*(t*A+3*w.r/t) ≤ w.slack at hs
    change u < d/2 at hr
    linarith only [hs,hh,hr]
  · filter_upwards [h] with s hs'
    exact ⟨_,hs'.2,scaled_cost m hK w.pos (Y j).pos hs'.1⟩

theorem fits_of_nested_profiles (hb : B.correct)
    (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    {m : ℕ} {hK : 0 < K} (hg : Geometry B Y w uniformCut (nested w) m hK A)
    (hs : 1000000*K*((m+1)*A+3*w.r/(m+1)) ≤ w.slack) : Fits B Y w :=
  fits_of_profiles hb he (fun _ => measurableSet_Ici) (nested_weight w) hg hs

end

end PlanarLJ.Cap.Rim
