import CapPushTriangle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push


namespace Disk

variable {B : Bulk ℝ} {X Y Z : Config ℝ} {p x : Pt} {s r : ℝ}

/-- A particle enters with unit credit. Its further increments pay
the attractive tail against each successive exterior. -/
def stock (s : ℝ) := if 0 ≤ s then 2-1/(1+s) else 0

def bank (X : Config ℝ) (x : Pt) (r : ℝ) := vsum X fun p => stock (r-len x p)

theorem stock_bounds (s : ℝ) : 0 ≤ stock s ∧ stock s ≤ 2 := by
  unfold stock
  split
  · rename_i h
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (le_add_of_nonneg_right h)
    constructor
    · linarith only [hi]
    exact sub_le_self _ (by positivity)
  norm_num

theorem stock_next (hs : 0 ≤ s) :
    stock (s+1)-stock s = 1 / ((1+s)*(2+s)) := by
  rw [stock,stock,if_pos (by linarith : 0 ≤ s+1),if_pos hs]
  field_simp
  ring

theorem stock_entry (h : s < 0) (h' : 0 ≤ s+1) :
    1 ≤ stock (s+1)-stock s := by
  rw [stock,stock,if_pos h',if_neg h.not_ge]
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (le_add_of_nonneg_right h')]

private theorem deep (hb : B.correct) (hz : PlanarLJ.Analysis.Sep (1/2) Z)
    (hs : 0 ≤ s) (hd : ∀ q ∈ Z, 1+s ≤ len p q) :
    -vsum Z (pair B p) ≤ 20000 / ((1+s)*(2+s)) := by
  let m := ⌈1+s⌉₊
  have hm : 1+s ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : 1 ≤ (m : ℝ) := by linarith only [hs,hm]
  have hp : 0 < m := by exact_mod_cast (show (0:ℝ)<m by linarith only [hm'])
  have hu : (m:ℝ) < 1+s+1 := Nat.ceil_lt_add_one (by positivity)
  have ht := tailEstimate B hb p (s := 1/2) (by norm_num) m hp Z hz (by
    intro q hq
    rw [natR_real,← len_sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hu,hs,hd q hq]) _)
  rw [natR_real] at ht
  have ha := sumCompare Z (fun q => (-2) * coeff B p q) (pair B p) (by
    intro q _
    rw [pairCoeff]
    linarith only [sq_nonneg (coeff B p q)])
  rw [sum_mul] at ha
  have hc : 0 ≤ vsum Z (coeff B p) :=
    (sum_zero Z).symm.le.trans (sumCompare _ _ _ fun q _ => coeffPos hb p q)
  have he : (1+s)*(2+s) ≤ 2*(m:ℝ)^4 := by
    calc
      _ ≤ (m:ℝ)*(2*m) :=
        mul_le_mul hm (by linarith only [hm,hs]) (by positivity) (by positivity)
      _ = 2*(m:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm' (by decide)) (by norm_num)
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+s)*(2+s))).mpr
  have hh := mul_le_mul
    (show -vsum Z (pair B p) ≤ 2 * vsum Z (coeff B p) by linarith only [ha]) he
    (by positivity) (by positivity)
  linarith only [hh,ht,alphaTwo hb]

theorem row (hb : B.correct) (hz : PlanarLJ.Analysis.Sep (1/2) Z)
    (hp : len x p ≤ r+1) (hd : ∀ q ∈ Z, r+1 < len x q) :
    -vsum Z (pair B p) ≤ 20000 * (stock (r+1-len x p) - stock (r-len x p)) := by
  rw [show r+1-len x p = r-len x p+1 by ring]
  rcases le_or_gt 0 (r-len x p) with hs|hs
  · rw [stock_next hs,← mul_div_assoc,mul_one]
    apply deep hb hz hs
    intro q hq
    linarith only [hd q hq,len_triangle x p q]
  have hh := rowBound B hb p (s := 1/2) (A := 64 * alpha B)
    (by norm_num) (by ring) Z hz
  linarith only [hh,alphaTwo hb,stock_entry hs (by linarith only [hp])]

/-- Sum across the actual partition. The complementary sites all
have zero credit at both radii. -/
theorem interaction (hb : B.correct) (hz : PlanarLJ.Analysis.Sep (1/2) Z)
    (h : X.Perm (Y ++ Z)) (hy : ∀ p ∈ Y, len x p ≤ r+1)
    (hd : ∀ q ∈ Z, r+1 < len x q) :
    -coupling B Y Z ≤ 20000 * (bank X x (r+1) - bank X x r) := by
  have he (t : ℝ) (ht : t ≤ r+1) :
      bank X x t = vsum Y (fun p => stock (t-len x p)) := by
    rw [bank,vsumPerm h,appendSum]
    have hh := vsumCongr Z (f := fun p => stock (t-len x p)) (g := fun _ => 0)
      (fun q hq => if_neg (show ¬0 ≤ t-len x q by linarith only [ht,hd q hq]))
    rw [hh,sum_zero,add_zero]
  rw [he _ le_rfl,he r (by linarith),← sumSub,← sum_mul,coupling,← neg_one_mul,← sum_mul]
  apply sumCompare
  intro p hp
  rw [neg_one_mul]
  exact row hb hz (hy p hp) hd

end Disk

end PlanarLJ.Cap.Count
