import CapRimSupply
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z v τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}
variable {a h η s : ℝ} {n : ℤ}

theorem Bound.over {P : Pt → Pt → Prop} (S : Finset Pt)
    (H : ∀ c ∈ S, Bound (P c) h) :
    Bound (fun x => ∃ c ∈ S, P c x) (S.card*h) := by
  induction S using Finset.induction_on with
  | empty =>
    intro X _ hX
    cases X with
    | nil => simp
    | cons x _ => simpa using hX x List.mem_cons_self
  | @insert i S hi ih =>
    apply ((H i (Finset.mem_insert_self _ _)).join
      (ih (fun _ hc => H _ (Finset.mem_insert_of_mem hc)))).sub
      (by rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring))
    rintro x ⟨c,hc,hx⟩
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact Or.inl hx
    exact Or.inr ⟨c,hc,hx⟩

theorem end_strips {f g : Pt → ℝ} (ax : Axes f g) (a v : ℝ) (m : ℕ) :
    Bound (fun x => abs (|f x|-a) ≤ 2*thickness m ∧
      pitch m-8*thickness m < |g x-v| ∧ |g x-v| ≤ pitch m) (9216*thickness m^2) := by
  have hs : 1 ≤ 2*thickness m := by linarith [thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  have ht : 1 ≤ 8*thickness m := by linarith
  apply ((signed_strips ax a (v+pitch m) hs ht).join
    (signed_strips ax a (v-pitch m) hs ht)).sub (by exact le_of_eq (by ring))
  rintro x ⟨hx,hl,hr⟩
  rw [abs_le] at hr
  rcases lt_abs.mp hl with h|h
  · exact Or.inl ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact Or.inr ⟨hx,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def seam (ν : Pt) (a : ℝ) (m : ℕ) (c x : Pt) :=
  edge ν a m c x ∧ gap ν m c x ≤ pitch m ∧ pitch m-8*thickness m < gap ν m c x

theorem seam_bound (hu : unit ν) (a : ℝ) (m : ℕ) (c : Pt) :
    Bound (seam ν a m c) (18432*thickness m^2) := by
  apply ((end_strips (frame hu) a (pitch m*c.2) m).join
    (end_strips (reverseFrame (frame hu)) a (pitch m*c.1) m)).sub (by linarith)
  rintro x ⟨he,hg,hh⟩
  rcases he with ⟨hk,ht⟩|⟨hk,ht⟩
  · exact Or.inl ⟨hk,lt_of_not_ge (fun h => hh.not_ge (gap_le.mpr ⟨ht,h⟩)),(gap_le.mp hg).2⟩
  exact Or.inr ⟨hk,lt_of_not_ge (fun h => hh.not_ge (gap_le.mpr ⟨h,ht⟩)),(gap_le.mp hg).1⟩

theorem edge_bound (hu : unit ν) (a : ℝ) (m : ℕ) (c : Pt) :
    Bound (fun x => edge ν a m c x ∧ gap ν m c x ≤ pitch m) (1152*thickness m*pitch m) := by
  have hs : 1 ≤ 2*thickness m := by linarith [thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  apply ((signed_strips (frame hu) a (pitch m*c.2) hs (pitch_one m)).join
    (signed_strips (reverseFrame (frame hu)) a (pitch m*c.1) hs (pitch_one m))).sub
    (by exact le_of_eq (by ring))
  rintro x ⟨he,hg⟩
  rcases he with ⟨hk,_⟩|⟨hk,_⟩
  · exact Or.inl ⟨hk,(gap_le.mp hg).2⟩
  exact Or.inr ⟨hk,(gap_le.mp hg).1⟩

def rectangle (m : ℕ) (c : Pt) : Rect :=
  ⟨pitch m*c.1,pitch m*c.2,pitch m,pitch m,pitch_one m,pitch_one m⟩

def rectangles (m : ℕ) (S : Finset Pt) := S.toList.map (rectangle m)

theorem rectangle_cost (m : ℕ) (S : Finset Pt) :
    areaCost (rectangles m S) = S.card*(64*pitch m*pitch m) := by
  rw [areaCost,rectangles,sumMap,vsum_finset S.nodup_toList,Finset.toList_toFinset]
  change (∑ _ ∈ S,64*pitch m*pitch m) = _
  rw [Finset.sum_const,nsmul_eq_mul]

def chargeAt (R η s : ℝ) (m : ℕ) (c : Pt) :=
  sideCharge R η (pitch m*c.1) (pitch m) (pitch m) s +
  sideCharge R η (pitch m*c.2) (pitch m) (pitch m) s

theorem charge_nonneg (R η s x : ℝ) (m : ℕ) :
    0 ≤ sideCharge R η (pitch m*x) (pitch m) (pitch m) s := by
  rw [sideCharge,Set.indicator]
  split <;> linarith [pitch_pos m]

theorem charge_lower (hR : 0 < R) (hη : 0 < η) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : aligned (reach R η s) m n) {u : ℝ} (hu : |u| = (n:ℝ)) :
    4*pitch m ≤ sideCharge R η (pitch m*u) (pitch m) (pitch m) s := by
  have h : s ∈ hit R η (pitch m*u) (pitch m) := by
    apply reaches hR hη hs
    rw [abs_mul,abs_of_pos (pitch_pos m),hu]
    exact le_trans ha (by linarith [pitch_pos m])
  rw [sideCharge,Set.indicator_of_mem h]

theorem rectangle_charge (hR : 0 < R) (hη : 0 < η) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ha : aligned (reach R η s) m n) {U S : Finset Pt}
    (hu : U ⊆ active R m n) (hsu : U ⊆ S) :
    U.card*(4*pitch m) ≤ swept R η (rectangles m S) s := by
  rw [swept,rectangles,sumMap,vsum_finset S.nodup_toList,Finset.toList_toFinset]
  change _ ≤ ∑ c ∈ S, chargeAt R η s m c
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsu
    (fun c _ _ => add_nonneg (charge_nonneg _ _ _ _ _) (charge_nonneg _ _ _ _ _)))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c hc
  rcases (Finset.mem_filter.mp (hu hc)).2.2.2 with h|h
  · exact (charge_lower hR hη hs ha h).trans (le_add_of_nonneg_right (charge_nonneg _ _ _ _ _))
  exact (charge_lower hR hη hs ha h).trans (le_add_of_nonneg_left (charge_nonneg _ _ _ _ _))

end


section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}
variable {d b η s : ℝ} {n : ℤ} {w : Window}

theorem tile_cost (hr : 10*pitch m ≤ R) (n : ℤ) (hd : 0 ≤ d)
    (hb : d*(4*pitch m) ≤ b) :
    ((active R m n).card:ℝ)*(18432*thickness m^2) + d*(1152*thickness m*pitch m) ≤
    10000000*((m+1)*b+((m:ℝ)+1)^4+R/(m+1)) := by
  have hp : 0 < R := by linarith [pitch_pos m]
  have h₁ : ((active R m n).card:ℝ)*(18432*thickness m^2) ≤ 41472*R/(m+1) := by
    apply (mul_le_mul_of_nonneg_right (active_count hr n) (by positivity :
      (0:ℝ) ≤ 18432*thickness m^2)).trans
    unfold pitch thickness
    exact le_of_eq (by field_simp; ring)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 288*thickness m by
    have := thick_pos m; positivity)
  have hb' : 0 ≤ b := le_trans (by have := pitch_pos m; positivity) hb
  unfold thickness at h₁ h₂ ⊢
  rw [mul_div_assoc] at h₁
  linarith only [h₁,h₂,show 0 ≤ ((m:ℝ)+1)*b by positivity,
    pow_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) 4,show 0 ≤ R/((m:ℝ)+1) by positivity]

def spoiled (B : Bulk ℝ) (Y : Layer) (A : Frame) (ν : Pt) (R : ℝ) (m : ℕ) :=
  (master R m).filter (broken B Y A ν m)

theorem Stock.bound (hb : B.correct) {T : Layout B Y E G k} {v : Fin k → Pt} (S : Stock T v)
    (hr : 10*pitch m ≤ R) (hη : 0 < η) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : G.a = reach R η s) (ha : aligned G.a m n) (ht : T.all n) :
    Bound ((S.pieces hb).failed hb (fun i => (S.hv i).2))
      (10000000*((m+1)*swept R η (rectangles m (spoiled B Y T.A ν R m)) s +
        ((m:ℝ)+1)^4+R/(m+1))) := by
  let U := (active R m n).filter (broken B Y T.A ν m)
  have hu : U ⊆ active R m n := Finset.filter_subset _ _
  have hU : U ⊆ spoiled B Y T.A ν R m := by
    intro c hc
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h₁).1,h₂⟩
  have hh := rectangle_charge G.pos hη hs (he ▸ ha) hu hU
  have h₁ := Bound.over (P := seam ν G.a m) (active R m n)
    (fun c _ => seam_bound G.unit G.a m c)
  have h₂ := Bound.over (P := fun c x => edge ν G.a m c x ∧ gap ν m c x ≤ pitch m) U
    (fun c _ => edge_bound G.unit G.a m c)
  apply (h₁.join h₂).sub (tile_cost hr n (Nat.cast_nonneg _) hh)
  intro x hx
  obtain ⟨c,hc,hg,he⟩ := cover_edge hr ha hx.1
  rcases lt_or_ge (pitch m-8*thickness m) (gap ν m c x) with h|h
  · exact Or.inl ⟨c,hc,he,hg,h⟩
  exact Or.inr ⟨c,Finset.mem_filter.mpr ⟨hc,S.broken_of_failed hb ht hc h hx⟩,he,hg⟩

theorem gauge_exists (hu : unit ν) (hm : 0 < m) (hr : 10*pitch m ≤ R)
    (hη : 0 < η) (hη' : η ≤ 1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ G : Gauge ν R m, G.a = reach R η s := by
  have hp : 0 < R := by linarith [pitch_pos m]
  have ht : thickness m^2 ≤ R := by
    have hh : thickness m ^ 2 ≤ pitch m :=
      pow_le_pow_right₀ (by linarith [thick_lower m,Nat.cast_nonneg (α:=ℝ) m])
        (show (2:ℕ) ≤ 3 by norm_num)
    linarith only [hr,hh,pitch_pos m]
  refine ⟨⟨reach R η s,hu,hp,hm,?_,?_,(Real.le_sqrt (thick_pos m).le hp.le).mpr ht⟩,rfl⟩
  · unfold reach
    linarith only [show 0 ≤ R*(η*√s) by positivity]
  have hs' : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs.2
  have hh := mul_le_one₀ hη' (Real.sqrt_nonneg s) hs'
  unfold reach
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

/-- The position hypothesis is a consequence of fixed-radius local
matching, charged only on the failed tiles of the common grid. -/
theorem positions (hb : B.correct) (hm : 0 < m) (hr : 10*pitch m ≤ w.r/Y.ε)
    (hη : 0 < η) (hη' : η ≤ 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x ∈ Y.X, Y.point x ∈ E ↔
      inSquare w.ν (2*reach (w.r/Y.ε) η s) (A.place x)) :
    Positions hb Y w E m 10000000
      (swept (w.r/Y.ε) η (rectangles m (spoiled B Y A w.ν (w.r/Y.ε) m)) s) := by
  obtain ⟨G,he⟩ := gauge_exists w.normal hm hr hη hη' hs
  obtain ⟨n,ha⟩ := align G.a m
  rw [← he] at h
  obtain ⟨k,T,hA,ht⟩ := layout B n (G := G) h
  subst A
  refine ⟨G,k,T.core hb,T.τ,?_⟩
  intro v hv
  obtain ⟨S⟩ := T.stock hv
  exact ⟨S.pieces hb,S.bound hb hr hη hs he ha ht⟩

end

end PlanarLJ.Cap.Rim
