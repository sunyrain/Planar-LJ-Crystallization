import CapRim
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical
variable {B : Bulk ℝ} {m : ℕ} {ν x y c d : Pt} {R h u v : ℝ}

/-- The two grid parities share one list of possible centres, measured
in units of h. Each parity partitions the plane into squares of side 2h. -/
def pitch (m : ℕ) := thickness m ^ 3

theorem pitch_wide (m : ℕ) : 100*thickness m ≤ pitch m := by
  have h : 10 ≤ thickness m := by unfold thickness; linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact (mul_le_mul_of_nonneg_right (show 100 ≤ thickness m ^ 2 by nlinarith)
    (thick_pos m).le).trans_eq (by unfold pitch; ring)

theorem pitch_one (m : ℕ) : 1 ≤ pitch m := by
  linarith only [pitch_wide m,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]

theorem pitch_pos (m : ℕ) : 0 < pitch m := zero_lt_one.trans_le (pitch_one m)

def axes (ν x : Pt) : Pt := (dot x ν,cross ν x)
def gap (ν : Pt) (m : ℕ) (c x : Pt) := dist (axes ν x) (pitch m • c)

theorem gap_le :
    gap ν m c x ≤ h ↔ |dot x ν-pitch m*c.1| ≤ h ∧ |cross ν x-pitch m*c.2| ≤ h := by
  rw [gap,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  rfl

theorem gap_step (hu : unit ν) (ht : 0 ≤ h) (hd : d2 x y ≤ h*h) (m : ℕ) (c : Pt) :
    gap ν m c x ≤ gap ν m c y + h := by
  obtain ⟨hx,hy⟩ := projections (frame hu) ht hd
  apply (dist_triangle _ (axes ν y) _).trans
  rw [add_comm]
  apply add_le_add le_rfl
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  exact ⟨abs_le.mpr hx,abs_le.mpr hy⟩

theorem gap_apart (hc : 2 ≤ dist c d) (ν : Pt) (m : ℕ) (x : Pt) :
    2*pitch m ≤ gap ν m c x + gap ν m d x := by
  apply le_trans _ (dist_triangle_left _ _ (axes ν x))
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (pitch_pos m),mul_comm]
  exact mul_le_mul_of_nonneg_left hc (pitch_pos m).le

theorem Bound.finite {p : Pt → Prop} {C : ℝ} (h : Bound p C)
    (hs : ∀ x, p x → ∀ y, p y → x ≠ y → 1 ≤ d2 x y) : {x | p x}.Finite := by
  by_contra hin
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨I,hi,he⟩ := Set.Infinite.exists_subset_card_eq hin n
  have hx : ∀ x ∈ I.toList, p x := fun _ hx => hi (Finset.mem_toList.mp hx)
  have hsep : Sep (1/2) I.toList :=
    ⟨I.nodup_toList,fun x h y k hn => le_trans (by norm_num) (hs x (hx x h) y (hx y k) hn)⟩
  have := h _ hsep hx
  rw [Finset.length_toList,he] at this
  exact hn.not_ge this

theorem lattice_finite (hb : B.correct) (hu : unit ν) (m : ℕ) (c : Pt) :
    {p | Lattice B.b p ∧ gap ν m c p ≤ 2*pitch m}.Finite := by
  have hw : 1 ≤ 2*pitch m := by linarith [pitch_one m]
  apply ((box_bound (frame hu) (pitch m*c.1) (pitch m*c.2) hw hw).sub le_rfl
    (p := _) (q := fun p => Lattice B.b p ∧ gap ν m c p ≤ 2*pitch m)
    (fun _ h => gap_le.mp h.2)).finite
  exact fun _ h _ k => latticeSep hb.2.1 h.1 k.1

def tick (x : ℝ) := ∃ i : ℤ, x = i
def parity (n : ℤ) (x : ℝ) := ∃ i : ℤ, x = (n:ℝ) + 2*i

theorem parity.tick {n : ℤ} (h : parity n u) : tick u := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨n+2*i,by push_cast; rfl⟩

theorem tick_dist (hx : tick u) (hy : tick v) (hne : u ≠ v) : 1 ≤ |u-v| := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have : i ≠ j := fun e => hne (congrArg _ e)
  rcases lt_or_gt_of_ne this with e|e
  · exact le_abs.mpr (Or.inr (by exact_mod_cast (show (1:ℤ) ≤ -(i-j) by omega)))
  · exact le_abs.mpr (Or.inl (by exact_mod_cast (show (1:ℤ) ≤ i-j by omega)))

theorem parity_dist {n : ℤ} (hx : parity n u) (hy : parity n v) (hne : u ≠ v) :
    2 ≤ |u-v| := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have hh := tick_dist (show tick (i:ℝ) from ⟨_,rfl⟩)
    (show tick (j:ℝ) from ⟨_,rfl⟩) (fun e => hne (by rw [e]))
  rw [show (n:ℝ)+2*i-((n:ℝ)+2*j) = 2*((i:ℝ)-j) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem ticks_d2 (hx : tick x.1 ∧ tick x.2) (hy : tick y.1 ∧ tick y.2)
    (hne : x ≠ y) : 1 ≤ d2 x y := by
  simp only [d2,csub,norm2,dot]
  by_cases h : x.1 = y.1
  · have hs := tick_dist hx.2 hy.2 (fun e => hne (Prod.ext h e))
    nlinarith only [sq_abs (x.2-y.2),hs,sq_nonneg (x.1-y.1)]
  · have hs := tick_dist hx.1 hy.1 h
    nlinarith only [sq_abs (x.1-y.1),hs,sq_nonneg (x.2-y.2)]

theorem basic_axes : Axes Prod.fst Prod.snd (R := ℝ) := by
  simpa [Axes,dot,cross] using frame (ν:=((1,0):Pt)) (by norm_num [unit,norm2,dot])

def centres (R : ℝ) (m : ℕ) := {c : Pt | tick c.1 ∧ tick c.2 ∧
  |c.1| ≤ 2*R/pitch m ∧ |c.2| ≤ 2*R/pitch m}

theorem centres_finite (R : ℝ) (m : ℕ) : (centres R m).Finite := by
  have h := le_max_left (1:ℝ) (2*R/pitch m)
  exact ((box_bound basic_axes 0 0 h h).sub le_rfl
    (q := fun x => x ∈ centres R m)
    (fun _ hx => by
      rw [sub_zero,sub_zero]
      exact ⟨le_max_of_le_right hx.2.2.1,le_max_of_le_right hx.2.2.2⟩)).finite
    (fun _ hx _ hy => ticks_d2 ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩)

def master (R : ℝ) (m : ℕ) := (centres_finite R m).toFinset

theorem mem_master : c ∈ master R m ↔ c ∈ centres R m := Set.Finite.mem_toFinset _

def active (R : ℝ) (m : ℕ) (n : ℤ) := (master R m).filter fun c =>
  parity n c.1 ∧ parity n c.2 ∧ (|c.1| = (n:ℝ) ∨ |c.2| = (n:ℝ))

variable {n : ℤ}

theorem active_apart (hc : c ∈ active R m n) (hd : d ∈ active R m n) (hne : c ≠ d) :
    2 ≤ dist c d := by
  obtain ⟨_,h₁,h₂,_⟩ := Finset.mem_filter.mp hc
  obtain ⟨_,k₁,k₂,_⟩ := Finset.mem_filter.mp hd
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  by_cases h : c.1 = d.1
  · exact le_max_of_le_right (parity_dist h₂ k₂ (fun e => hne (Prod.ext h e)))
  · exact le_max_of_le_left (parity_dist h₁ k₁ h)

theorem active_count (hr : 10*pitch m ≤ R) (n : ℤ) :
    ((active R m n).card:ℝ) ≤ 1152*R/pitch m := by
  let S := active R m n
  have h (x) (hx : x ∈ S.toList) := Finset.mem_filter.mp (Finset.mem_toList.mp hx)
  have hs : Sep (1/2) S.toList := by
    refine ⟨S.nodup_toList,?_⟩
    intro x hx y hy hn
    have h₁ := mem_master.mp (h _ hx).1
    have h₂ := mem_master.mp (h _ hy).1
    exact (show (1/2:ℝ)*(1/2) ≤ 1 by norm_num).trans
      (ticks_d2 ⟨h₁.1,h₁.2.1⟩ ⟨h₂.1,h₂.2.1⟩ hn)
  have hw : 1 ≤ 2*R/pitch m := (le_div_iff₀ (pitch_pos m)).mpr
    (by linarith [pitch_pos m])
  rw [← Finset.length_toList]
  apply le_trans _ (show 288*1*(2*R/pitch m)+288*1*(2*R/pitch m) ≤ 1152*R/pitch m by
    exact le_of_eq (by ring))
  apply ((signed_strips basic_axes n 0 le_rfl hw).join
    (signed_strips (reverseFrame basic_axes) n 0 le_rfl hw)) _ hs
  intro x hx
  obtain ⟨h₁,_,_,h₂⟩ := h _ hx
  obtain ⟨_,_,hx₁,hx₂⟩ := mem_master.mp h₁
  rw [sub_zero,sub_zero]
  rcases h₂ with e|e
  · exact Or.inl ⟨by rw [e,sub_self,abs_zero]; norm_num,hx₂⟩
  · exact Or.inr ⟨by rw [e,sub_self,abs_zero]; norm_num,hx₁⟩

end


section
open Classical
variable {ν x c : Pt} {R a u v : ℝ} {m : ℕ} {n : ℤ}

def aligned (a : ℝ) (m : ℕ) (n : ℤ) := |a-pitch m*n| ≤ pitch m/2

theorem align (a : ℝ) (m : ℕ) : ∃ n : ℤ, aligned a m n := by
  obtain ⟨n,hk,hl⟩ := near_integer (a/pitch m)
  have hh := mul_le_mul_of_nonneg_left hk (pitch_pos m).le
  have hi := mul_le_mul_of_nonneg_left hl (pitch_pos m).le
  rw [mul_sub,mul_div_cancel₀ _ (pitch_pos m).ne'] at hh
  rw [mul_add,mul_div_cancel₀ _ (pitch_pos m).ne'] at hi
  exact ⟨n,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem snap (m : ℕ) (n : ℤ) (x : ℝ) :
    ∃ v : ℝ, parity n v ∧ |x-pitch m*v| ≤ pitch m := by
  obtain ⟨j,hk,hl⟩ := near_integer ((x/pitch m-n)/2)
  have hh := mul_le_mul_of_nonneg_left hk (pitch_pos m).le
  have hi := mul_le_mul_of_nonneg_left hl (pitch_pos m).le
  rw [mul_sub,← mul_div_assoc,mul_sub,mul_div_cancel₀ _ (pitch_pos m).ne'] at hh
  rw [mul_add,← mul_div_assoc,mul_sub,mul_div_cancel₀ _ (pitch_pos m).ne'] at hi
  exact ⟨_,⟨j,rfl⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem snap_edge (ha : aligned a m n) (hv : parity n v)
    (hu : abs (|u|-a) ≤ 2*thickness m) (hk : |u-pitch m*v| ≤ pitch m) :
    |v| = (n:ℝ) ∧ |u-pitch m*v| ≤ pitch m-8*thickness m := by
  have hw := pitch_wide m
  have ht := thick_pos m
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  obtain ⟨hx,hy⟩ := abs_le.mp hk
  obtain ⟨k,hk,hg,hd⟩ : ∃ k : ℝ, parity n k ∧ |k| = (n:ℝ) ∧
      |u-pitch m*k| ≤ pitch m/2+2*thickness m := by
    have hn : 0 ≤ (n:ℝ) := by
      by_contra! he
      have he' : (n:ℝ) ≤ -1 := by
        have : n < 0 := by exact_mod_cast he
        exact_mod_cast (show n ≤ -1 by omega)
      linarith only [(abs_le.mp hu).2,hl,hr,abs_nonneg u,hw,ht,
        mul_le_mul_of_nonneg_left he' (pitch_pos m).le]
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h,abs_le] at hu
      exact ⟨n,⟨0,by simp⟩,abs_of_nonneg hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · rw [abs_of_nonpos h,abs_le] at hu
      exact ⟨-(n:ℝ),⟨-n,by push_cast; ring⟩,(abs_neg _).trans (abs_of_nonneg hn),
        abs_le.mpr ⟨by linarith,by linarith⟩⟩
  suffices e : v = k by rw [e]; exact ⟨hg,by linarith⟩
  by_contra he
  have h := mul_le_mul_of_nonneg_left (parity_dist hv hk he) (pitch_pos m).le
  rw [← abs_of_pos (pitch_pos m),← abs_mul,abs_of_pos (pitch_pos m),mul_sub] at h
  rcases le_abs.mp h with h|h <;> linarith only [h,hx,hy,(abs_le.mp hd).1,(abs_le.mp hd).2,ht,hw]

def edge (ν : Pt) (a : ℝ) (m : ℕ) (c x : Pt) :=
  (abs (|dot x ν|-a) ≤ 2*thickness m ∧ |dot x ν-pitch m*c.1| ≤ pitch m-8*thickness m) ∨
  (abs (|cross ν x|-a) ≤ 2*thickness m ∧ |cross ν x-pitch m*c.2| ≤ pitch m-8*thickness m)

/-- Every shallow point has a tile on which its radial coordinate is
well inside. This includes points near the four corners. -/
theorem cover_edge {G : Gauge ν R m} (hr : 10*pitch m ≤ R)
    (ha : aligned G.a m n) (hx : G.shallow x) :
    ∃ c ∈ active R m n, gap ν m c x ≤ pitch m ∧ edge ν G.a m c x := by
  obtain ⟨u,hu,hx₁⟩ := snap m n (dot x ν)
  obtain ⟨v,hv,hx₂⟩ := snap m n (cross ν x)
  have hw : |radius ν x-G.a| ≤ 2*thickness m := by
    obtain ⟨h₁,h₂⟩ := hx
    unfold Gauge.deep at h₁
    unfold Gauge.far at h₂
    rw [abs_le]
    constructor <;> linarith [thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  have hm (s q : ℝ) (hs : |s| ≤ radius ν x) (hq : |s-pitch m*q| ≤ pitch m) :
      |q| ≤ 2*R/pitch m := by
    rw [le_div_iff₀ (pitch_pos m),mul_comm,← abs_of_pos (pitch_pos m),← abs_mul]
    have he := abs_sub_abs_le_abs_sub (pitch m*q) s
    rw [abs_sub_comm] at he
    linarith only [he,hs,hq,(abs_le.mp hw).2,G.high,hr,pitch_wide m,pitch_pos m]
  have hh : (u,v) ∈ master R m := mem_master.mpr
    ⟨hu.tick,hv.tick,hm _ _ (radius_abs ν x).1 hx₁,hm _ _ (radius_abs ν x).2 hx₂⟩
  unfold radius at hw
  rcases max_choice |dot x ν| |cross ν x| with h|h <;> rw [h] at hw
  · obtain ⟨h₁,h₂⟩ := snap_edge ha hu hw hx₁
    exact ⟨_,Finset.mem_filter.mpr ⟨hh,hu,hv,Or.inl h₁⟩,gap_le.mpr ⟨hx₁,hx₂⟩,Or.inl ⟨hw,h₂⟩⟩
  · obtain ⟨h₁,h₂⟩ := snap_edge ha hv hw hx₂
    exact ⟨_,Finset.mem_filter.mpr ⟨hh,hu,hv,Or.inr h₁⟩,gap_le.mpr ⟨hx₁,hx₂⟩,Or.inr ⟨hw,h₂⟩⟩

end

end PlanarLJ.Cap.Rim
