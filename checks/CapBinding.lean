import CapProof
import LJ.Virial
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X Y : Config ℝ} {n : ℕ} {r : ℝ}

/-- At equilibrium the dilation identity rules out a configuration
with all distances greater than twice the pair-minimizing distance. -/
theorem close_pair (hb : B.correct) (hm : minimum B n (F n)) (hn : 2 ≤ n)
    (hx : admissible n X) (he : energy B X = F n) (hr : 0 < r) (ha : r^6 = alpha B) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ d2 x y ≤ 4*r^2 := by
  by_contra! hh
  have ht (x : Pt) (hx' : x ∈ X) (y : Pt) (hy : y ∈ X) :
      64*alpha B*(invSix x y)^2 ≤ (invSix x y)^1 := by
    by_cases hs : x = y
    · simp [invSix,hs]
    have hd := pow_le_pow_left₀ (by positivity) (hh x hx' y hy hs).le 3
    have hp := squarePos x y hs
    rw [invSix,if_neg hs,pow_one,← ha]
    field_simp
    linarith only [hd]
  have hu := sumCompare X (fun x => vsum X fun y => 64*alpha B*(invSix x y)^2)
    (fun x => vsum X fun y => (invSix x y)^1) (fun x h => sumCompare _ _ _ (ht x h))
  simp only [sum_mul] at hu
  have h₁ : 64*(alpha B * moment 2 X) ≤ moment 1 X := by
    unfold moment
    linarith only [hu]
  rw [(finiteVirial realField hb hn hm hx he).1] at h₁
  linarith only [h₁,momentPositive hn hx 1]

def shifts (X Y : Config ℝ) := X.flatMap fun x => Y.map (csub x)

theorem mem_shifts {z : Pt} : z ∈ shifts X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, csub x y = z := by
  simp only [shifts,List.mem_flatMap,List.mem_map]

theorem shift_distance (p x y : Pt) : d2 x (plusP p y) = d2 p (csub x y) := by
  simp only [d2,plusP,csub,norm2,dot]
  ring

theorem shift_sum (X Y : Config ℝ) (f : Pt → ℝ) :
    vsum (shifts X Y) f = vsum X (fun x => vsum Y fun y => f (csub x y)) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change vsum (Y.map (csub x) ++ shifts X Y) f = _ + _
    rw [appendSum,sumMap,ih]
    rfl

theorem shift_count (X Y : Config ℝ) : (shifts X Y).length = X.length * Y.length := by
  induction X with
  | nil => simp [shifts]
  | cons x X ih =>
    change (Y.map (csub x) ++ shifts X Y).length = _
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]

theorem double_sum {Z : Config ℝ} {a b : Pt}
    (ha : a ∈ Z) (hb : b ∈ Z) (hne : a ≠ b) {f : Pt → ℝ}
    (h : ∀ z ∈ Z, f z < 0) :
    vsum Z f ≤ f a + f b ∧ (2 < Z.length → vsum Z f < f a + f b) := by
  obtain ⟨Y,hp⟩ := permSite ha
  have hy := (List.mem_cons.mp (hp.mem_iff.mp hb)).resolve_left hne.symm
  obtain ⟨W,hq⟩ := permSite hy
  have hh (z : Pt) (hz : z ∈ W) : f z < 0 := h z
    (hp.mem_iff.mpr (List.mem_cons_of_mem _ (hq.mem_iff.mpr (List.mem_cons_of_mem _ hz))))
  have h₀ := sumCompare W f (fun _ => 0) (fun z hz => (hh z hz).le)
  rw [sum_zero] at h₀
  rw [vsumPerm hp,permLen hp,permLen hq]
  change f a + vsum Y f ≤ _ ∧ (_ → f a + vsum Y f < _)
  rw [vsumPerm hq]
  change f a + (f b + vsum W f) ≤ _ ∧ (_ → f a + (f b + vsum W f) < _)
  exact ⟨by linarith,fun _ => by linarith only [negativeSum W f (by omega) hh]⟩

theorem contact_sum (hr : 0 < r) (ha : r^6 = alpha B) {p u v : Pt}
    (hu : u ∈ shifts X Y) (hv : v ∈ shifts X Y) (hne : u ≠ v)
    (h₁ : d2 p u = r^2) (h₂ : d2 p v = r^2)
    (hall : ∀ z ∈ shifts X Y, r^2 ≤ d2 p z) :
    (∀ x ∈ X, ∀ z ∈ Y.map (plusP p), x ≠ z) ∧
      coupling B X (Y.map (plusP p)) ≤ -2 ∧
      (2 < X.length * Y.length → coupling B X (Y.map (plusP p)) < -2) := by
  have hn (x : Pt) (hx : x ∈ X) (y : Pt) (hy : y ∈ Y) : x ≠ plusP p y := by
    have ht := hall (csub x y) (mem_shifts.mpr ⟨x,hx,y,hy,rfl⟩)
    rw [← shift_distance] at ht
    intro he
    rw [he] at ht
    simp only [d2,csub,norm2,dot,sub_self,mul_zero,add_zero] at ht
    exact (pow_pos hr 2).not_ge ht
  refine ⟨fun x hx z hz => ?_,?_⟩
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hn x hx y hy
  let f (z : Pt) := lj (alpha B) (d2 p z)
  have h : coupling B X (Y.map (plusP p)) = vsum (shifts X Y) f := by
    rw [shift_sum,coupling]
    apply vsumCongr
    intro x hx
    rw [sumMap]
    apply vsumCongr
    intro y hy
    rw [pair,if_neg (hn x hx y hy),shift_distance]
  rw [h]
  have hs (z : Pt) (hz : z ∈ shifts X Y) : f z < 0 := by
    have hl := hall z hz
    have hd : 0 < d2 p z := lt_of_lt_of_le (sq_pos_of_pos hr) hl
    have h₀ : 0 < alpha B / (d2 p z)^3 := div_pos (ha ▸ pow_pos hr _) (by positivity)
    have h₁ : alpha B / (d2 p z)^3 ≤ 1 := by
      rw [div_le_one (by positivity),← ha,show 6 = 2*3 from rfl,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hl 3
    unfold f lj
    linarith only [h₀,mul_le_mul_of_nonneg_left h₁ h₀.le]
  have he := double_sum hu hv hne hs
  have hm : f u = -1 ∧ f v = -1 := by
    unfold f
    rw [h₁,h₂,sq,ljContact hr ha]
    exact ⟨rfl,rfl⟩
  rw [hm.1,hm.2,shift_count] at he
  norm_num at he
  exact he

theorem close_shifts (hb : B.correct) (hm : minimum B n (F n)) (hn : 2 ≤ n)
    (hx : admissible n X) (he : energy B X = F n) (hy : 0 < Y.length)
    (hr : 0 < r) (ha : r^6 = alpha B) :
    ∃ x ∈ shifts X Y, ∃ y ∈ shifts X Y, x ≠ y ∧ d2 x y ≤ 4*r^2 := by
  obtain ⟨a,ha',b,hb',hne,hd⟩ := close_pair hb hm hn hx he hr ha
  obtain ⟨q,hq⟩ := nonemptySites hy
  refine ⟨csub a q,mem_shifts.mpr ⟨a,ha',q,hq,rfl⟩,
    csub b q,mem_shifts.mpr ⟨b,hb',q,hq,rfl⟩,fun h => hne ?_,?_⟩
  · simp only [csub,Prod.mk.injEq,sub_left_inj] at h
    exact Prod.ext h.1 h.2
  · simpa only [d2,csub,norm2,dot,sub_sub_sub_cancel_right] using hd

end PlanarLJ.Cap
