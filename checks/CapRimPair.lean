import CapAverage

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
/-- The neighbour displacement has a small leading part γv. These are
two ordinary distance tests, independent of the interaction potential. -/
def CloseBond (x y a v : Pt) (γ t : ℝ) : Prop :=
  d2 (csub y x) a ≤ t^2*norm2 a ∧
  d2 (csub y x) (plusP a (scale γ v)) ≤ (t^2)^2*norm2 a

theorem norm_pos (a : Pt) : 0 ≤ norm2 a := by
  unfold norm2 dot
  nlinarith [sq_nonneg a.1,sq_nonneg a.2]

theorem dot_bound {a b : Pt} {t : ℝ} (ht : 0 ≤ t)
    (hb : norm2 b ≤ t^2*norm2 a) : |dot a b| ≤ t*norm2 a := by
  have hs : dot a b ^ 2 ≤ norm2 a * norm2 b := by
    rw [← sub_nonneg,show norm2 a * norm2 b - dot a b ^ 2 = cross a b ^ 2 by
      unfold norm2 dot cross; ring]
    exact sq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg ht (norm_pos _))
  rw [sq_abs]
  exact hs.trans ((mul_le_mul_of_nonneg_left hb (norm_pos a)).trans_eq (by ring))

theorem close_ratio {x y a v : Pt} {γ t : ℝ} (hp : 0 < norm2 a)
    (ht : 0 < t) (hs : 24*t ≤ 1) (h : CloseBond x y a v γ t) :
    let r := (d2 x y - norm2 a)/norm2 a
    |r| ≤ 3*t ∧ |r - 2*γ*dot a v/norm2 a| ≤ 3*t^2 := by
  let b := csub (csub y x) a
  have hb : norm2 b ≤ t^2*norm2 a := h.1
  have hh : norm2 (csub b (scale γ v)) ≤ (t^2)^2*norm2 a := by
    rw [show csub b (scale γ v) = csub (csub y x) (plusP a (scale γ v)) by
      ext <;> simp [b,csub,scale,plusP] <;> ring]
    exact h.2
  have he : d2 x y - norm2 a = 2*dot a b + norm2 b := by
    simp only [b,d2,norm2,dot,csub]
    ring
  have hj : dot a (csub b (scale γ v)) = dot a b - γ*dot a v := by
    unfold dot csub scale
    simp only
    ring
  have ht' := mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hp.le
  have hu := abs_le.mp (dot_bound ht.le hb)
  have hv := abs_le.mp (dot_bound (sq_nonneg t) hh)
  rw [hj] at hv
  dsimp only
  constructor
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,he,abs_le]
    constructor <;> linarith only [hu.1,hu.2,hb,ht',norm_pos b]
  · rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,he,abs_le]
    constructor <;> linarith only [hv.1,hv.2,hb,norm_pos b]

/-- Apply the algebraic pair remainder from the separation proof. -/
theorem ratio_price {t h r a : ℝ} (ht : 0 < t) (hs : 24*t ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 2) (hh : |h| ≤ 3*t) (hr : |h-r| ≤ 3*t^2) :
    (a*(1/(1+h)^3))^2 - 2*(a*(1/(1+h)^3)) ≤
      a^2-2*a + 6*a*(1-a)*r + 1200018*t^2*a := by
  have hp : 0 < 1+h := by linarith only [(abs_le.mp hh).1,hs]
  have hw : -1 ≤ h/(4*t) ∧ h/(4*t) ≤ 1 := by
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,ht]
  have hm := pairRemainder (t:=2*t) (by positivity) (by linarith) hw
    (e:=0) ⟨le_rfl,by norm_num⟩ (h:=h) (by field_simp; ring)
    (b:=1/(1+h)^3) (by field_simp) (a:=a) ⟨ha.1,by linarith [ha.2]⟩
  have he : 2*t*(12*a*(1-a)*(h/(4*t))) = 6*a*(1-a)*h := by field_simp; ring
  rw [he] at hm
  have hq : (1-a)*(h-r) ≤ 3*t^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |1-a| ≤ 1 from abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩)
      (abs_nonneg (h-r))).trans (by simpa using hr)
  linarith only [hm,mul_le_mul_of_nonneg_left hq ha.1]

def coefficient (B : Bulk ℝ) (a : Pt) (γ : ℝ) :=
  let c := coeff B origin a
  scale (12*c*(1-c)*γ/norm2 a) a

theorem bond_price {B : Bulk ℝ} (hb : B.correct) {x y a v : Pt} {γ t : ℝ}
    (ht : 0 < t) (hs : 24*t ≤ 1) (ha : 1 ≤ norm2 a)
    (h : CloseBond x y a v γ t) :
    pair B x y ≤ pair B origin a + dot (coefficient B a γ) v +
      1200018*t^2*coeff B origin a := by
  have hp : 0 < norm2 a := by linarith
  let r := (d2 x y - norm2 a)/norm2 a
  have hr : d2 x y = norm2 a*(1+r) := by unfold r; field_simp; ring
  obtain ⟨h₁,h₂⟩ := close_ratio hp ht hs h
  have hr' : 0 < 1+r := by linarith only [(abs_le.mp h₁).1,hs]
  have hxy : x ≠ y := by
    intro he
    have : 0 < d2 x y := hr.symm ▸ mul_pos hp hr'
    simp [he,d2,norm2,dot,csub] at this
  have ho : origin ≠ a := by
    intro he
    rw [← he,normOrigin] at hp
    exact lt_irrefl _ hp
  have hc : coeff B origin a ≤ 2 := by
    rw [coeff,if_neg ho,distSymm,distZero,div_le_iff₀ (by positivity)]
    linarith only [alphaTwo hb,one_le_pow₀ ha (n:=3)]
  have hq : coeff B x y = coeff B origin a * (1/(1+r)^3) := by
    rw [coeff,if_neg hxy,coeff,if_neg ho,distSymm origin a,distZero,hr,mul_pow]
    field_simp
  have hd : dot (coefficient B a γ) v =
      6*coeff B origin a*(1-coeff B origin a)*(2*γ*dot a v/norm2 a) := by
    unfold coefficient scale dot
    simp only
    ring
  rw [pairCoeff,pairCoeff,hq,hd]
  exact ratio_price ht hs ⟨coeffPos hb _ _,hc⟩ h₁ h₂

end

section
variable {B : Bulk ℝ} {ν x y : Pt}

/-- All charges depend only on a count at the indicated depth.
Depth zero is reserved for rows at gaps and failed pieces. -/
def unitCost (m : ℕ) : ℝ := 1/(((m:ℝ)+1)*(m+2))
def cost (m : ℕ) : ℝ := 1000000 * unitCost m
def tol (m : ℕ) : ℝ := 1/(24*((m:ℝ)+1))

theorem tol_pos (m : ℕ) : 0 < tol m := by unfold tol; positivity

theorem tol_small (m : ℕ) : 24*tol m ≤ 1 := by
  rw [tol,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem coeff_total (hb : B.correct) {s : ℝ} (hs : 0 < s)
    {X : Config ℝ} (hX : Sep s X) (hx : x ∈ X) :
    5*s^6*vsum X (coeff B x) ≤ 192*alpha B := by
  obtain ⟨Y,Z,hp,hy,hz⟩ := PlanarLJ.Analysis.partition X (fun y => x = y)
  obtain ⟨_,sz,_,hZ⟩ := sepPart hX hp
  have he : vsum Y (coeff B x) = 0 := by
    rw [← sum_zero Y]
    exact vsumCongr _ (fun y h => by rw [coeff,if_pos (hy y h)])
  have hh := tailEstimate B hb x hs 1 (by decide) Z sz (by
    intro z h
    simpa only [natR_real,Nat.cast_one,one_mul,sq] using hX.2 x hx z (hZ z h) (hz z h))
  rw [vsumPerm hp,appendSum,he,zero_add]
  simpa only [natR_real,Nat.cast_one,one_pow,mul_one] using hh

theorem bulk_lower (hb : B.correct) : -23 ≤ eStar B := by
  have hh : -46 ≤ 2*eStar B := by
    rw [← bulkValue B hb]
    apply ge_of_tendsto' (((limit_iff.mp hb.2.2.2.2.2).const_mul (alpha B^2)).sub
      ((limit_iff.mp hb.2.2.2.2.1).const_mul (2*alpha B)))
    intro j
    change -46 ≤ alpha B^2*Zsum B.b 6 j - 2*alpha B*Zsum B.b 3 j
    have hg := rowBound B hb origin (by norm_num : (0:ℝ) < 1)
      (A:=alpha B) (by ring) _ (latticeSepBox hb.1 hb.2.1 j)
    have he : (plusP origin : Pt → Pt) = id := by
      funext z
      ext <;> simp [plusP,origin]
    rw [← translatedRow B origin,he,List.map_id]
    linarith only [hg,alphaTwo hb]
  linarith

theorem crude (hb : B.correct) {X : Config ℝ} (hX : Sep (1/2) X) (hx : x ∈ X) :
    -1000 ≤ rowDelta B X x ∧ rowDelta B X x ≤ 400000 := by
  have hl := rowBound B hb x (by norm_num : (0:ℝ) < 1/2)
    (A:=64*alpha B) (by ring) _ hX
  have hu := sumCompare X (pair B x) (fun y => 128*coeff B x y) (by
    intro y hy
    have hh : coeff B x y ≤ 128 := by
      by_cases hn : x = y
      · simp [coeff,hn]
      have hd : 1/4 ≤ d2 x y := by linarith only [hX.2 x hx y hy hn]
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hd 3
      rw [coeff,if_neg hn,div_le_iff₀ (pow_pos (squarePos x y hn) 3)]
      linarith only [ht,alphaTwo hb]
    rw [pairCoeff]
    nlinarith only [mul_le_mul_of_nonneg_right hh (coeffPos hb x y),coeffPos hb x y])
  rw [sum_mul] at hu
  unfold rowDelta
  constructor
  · linarith only [hl,alphaTwo hb,negativeBulk hb]
  · linarith only [hu,coeff_total hb (by norm_num) hX hx,alphaTwo hb,bulk_lower hb]

/-- Site data only. The limiting exterior cost is constructed later. -/
structure Cell (B : Bulk ℝ) (ν : Pt) where
  l : ℝ
  X : Config ℝ
  pos : 0 < l
  ok : admissibleCell B Real.sqrt ν l X

namespace Cell

variable (C : Cell B ν)

def member (x : Pt) := x ∈ C.X ∨ referenceSite B ν x ∧ ¬inSquare ν C.l x
def sites (k : ℕ) := C.X ++ extSites B ν C.l k

theorem inside {k : ℕ} (hx : x ∈ C.sites k) : C.member x := by
  rcases List.mem_append.mp hx with h|h
  · exact Or.inl h
  obtain ⟨ha,hb,hc⟩ := mem_extSites.mp h
  exact Or.inr ⟨⟨⟨k,ha⟩,hb⟩,hc⟩

theorem separated (hb : B.correct) (k : ℕ) : Sep (1/2) (C.sites k) := by
  refine ⟨ext_append C.ok C.ok.1 (ext_sep hb _ _ _).1 (fun _ h => h) (fun _ h => h),?_⟩
  intro x hx y hy hn
  linarith only [C.ok.2.2.2 _ _ (C.inside hx) (C.inside hy) hn]

theorem appears (hx : C.member x) : ∀ᶠ k in atTop, x ∈ C.sites k := by
  rcases hx with h|⟨⟨hl,hn⟩,ho⟩
  · exact Eventually.of_forall (fun k => List.mem_append.mpr (Or.inl h))
  obtain ⟨n,hh⟩ := finiteCutoff [x] (b:=B.b) (by simpa)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact List.mem_append.mpr (Or.inr (mem_extSites.mpr
    ⟨hh k hk _ List.mem_cons_self,hn,ho⟩))

theorem contains {Y : Config ℝ} (h : ∀ y ∈ Y, C.member y) :
    ∀ᶠ k in atTop, ∀ y ∈ Y, y ∈ C.sites k := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    filter_upwards [C.appears (h y List.mem_cons_self),
      ih (fun z hz => h z (List.mem_cons_of_mem y hz))] with k hy hY
    exact fun z hz => (List.mem_cons.mp hz).elim (fun e => by rwa [e]) (hY z)

theorem trim (hb : B.correct) {Y : Config ℝ} (hn : Y.Nodup)
    (h : ∀ y ∈ Y, C.member y)
    (hc : ∀ y, C.member y → d2 x y < 1 → y ∈ Y) :
    ∀ᶠ k in atTop, cellRow B ν C.l C.X k x ≤ rowDelta B Y x := by
  filter_upwards [C.contains h] with k hk
  have ht := trim_negative (C.separated hb k).1 hn hk (f:=pair B x)
    (fun y hy ho => attract_unit hb (le_of_not_gt (fun hd => ho (hc y (C.inside hy) hd))))
  unfold cellRow rowDelta
  rw [ext_row,← appendSum]
  exact sub_le_sub (div_le_div_of_nonneg_right ht (by norm_num)) le_rfl

theorem crude_row (hb : B.correct) (hx : x ∈ C.X) :
    ∀ᶠ k in atTop, cellRow B ν C.l C.X k x ≤ 400000 := by
  filter_upwards with k
  have ht := (crude hb (C.separated hb k) (List.mem_append.mpr (Or.inl hx))).2
  rw [rowDelta,sites,appendSum,← ext_row] at ht
  exact ht

end Cell

end

section
/-- The sample may be translated and rotated before fitting the cell. -/
structure Frame where
  place : Pt → Pt
  iso : ∀ x y, d2 (place x) (place y) = d2 x y

theorem Frame.inj (A : Frame) : Function.Injective A.place := by
  intro x y he
  by_contra hn
  have hp := squarePos x y hn
  rw [← A.iso,he] at hp
  simp [d2,norm2,dot,csub] at hp

theorem Frame.row (A : Frame) (B : Bulk ℝ) (x : Pt) (X : Config ℝ) :
    rowDelta B (X.map A.place) (A.place x) = rowDelta B X x := by
  rw [rowDelta,rowDelta,sumMap]
  congr 2
  exact vsumCongr _ (fun y _ => by simp [pair,A.inj.eq_iff,A.iso])

theorem tail_cost {m : ℕ} (hm : 0 < m) : 5000/(m:ℝ)^4 ≤ cost m := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold cost unitCost
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : (m:ℝ)+1 ≤ 2*m := by linarith
  have h₂ : (m:ℝ)+2 ≤ 3*m := by linarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [h₃,pow_le_pow_right₀ h (by decide : 2 ≤ 4),sq_nonneg (m:ℝ)]

variable {B : Bulk ℝ} {ν x : Pt} {C : Cell B ν} {A : Frame} {Y : Layer} {m : ℕ}

/-- Old rows only require retention up to depth m and no new close
contacts. Beyond that depth only missing attraction can raise the row. -/
def Retained (C : Cell B ν) (A : Frame) (Y : Layer) (x : Pt) (m : ℕ) :=
  0 < m →
    (∀ y ∈ Y.X, d2 x y ≤ (m:ℝ)*m → C.member (A.place y)) ∧
    (∀ z, C.member z → d2 (A.place x) z < 1 → ∃ y ∈ Y.X, A.place y = z)

theorem retained_row (hb : B.correct) (h : Retained C A Y x m) (hx : x ∈ Y.X)
    (hc : A.place x ∈ C.X) : ∀ᶠ k in atTop,
    cellRow B ν C.l C.X k (A.place x) ≤ rowDelta B Y.X x + cost m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · filter_upwards [C.crude_row hb hc] with k hk
    norm_num [cost,unitCost]
    linarith only [hk,(crude hb Y.sep hx).1]
  obtain ⟨ha,hb'⟩ := h hm
  obtain ⟨U,V,hp,hu,hv⟩ := PlanarLJ.Analysis.partition Y.X
    (fun y => d2 x y ≤ (m:ℝ)*m)
  obtain ⟨su,sv,hU,_⟩ := sepPart Y.sep hp
  have h₁ : ∀ y ∈ U.map A.place, C.member y := by
    intro z h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact ha y (hU y hy) (hu y hy)
  have h₂ : ∀ z, C.member z → d2 (A.place x) z < 1 → z ∈ U.map A.place := by
    intro z hz hd
    obtain ⟨y,hy,rfl⟩ := hb' z hz hd
    rw [A.iso] at hd
    refine List.mem_map.mpr ⟨y,?_,rfl⟩
    rcases List.mem_append.mp (hp.mem_iff.mp hy) with h|h
    · exact h
    exact False.elim (hv y h (hd.le.trans
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hm))))
  have ht := remote_row (x:=x) hb hm sv (fun y hy => le_of_not_ge (hv y hy))
  filter_upwards [C.trim hb (su.1.map A.inj) h₁ h₂] with k hk
  rw [A.row,rowDelta] at hk
  rw [rowDelta,vsumPerm hp,appendSum]
  have hl := tail_cost hm
  simp only [div_eq_mul_inv] at ht hl hk ⊢
  linarith only [ht,hl,hk]

end

end PlanarLJ.Cap.Rim
