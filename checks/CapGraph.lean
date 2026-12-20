import CapProof
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Classical

variable {B : Bulk ℝ} {X : Config ℝ} {x y : Pt}

/-- The full overlap estimate, expressed in squared distance. -/
def Margin (J : KernelData B) : Prop :=
  ∀ {s : ℝ}, (855/1000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 →
    1/2000 ≤ s^4 * (lj (alpha B) s - J.H s + penal Real.sqrt (s/2))

/-- A receiving leg must be shorter than 0.93. Only these legs
need four copies of the penalty reserved for blocked pairs. -/
def held (X : Config ℝ) (x z : Pt) :=
  if d2 x z < (93/100:ℝ)^2 then reserve Real.sqrt X x z else 0

theorem debit_limit (hn : X.Nodup) (hs : Loose X) (hx : x ∈ X) :
    vsum X (debit Real.sqrt X x) ≤ 2*vsum X (held X x) := by
  unfold debit
  rw [sum_switch,← sum_mul]
  apply sumCompare
  intro z hz
  by_cases he : d2 x z < (93/100:ℝ)^2
  · rw [held,if_pos he,sum_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (countHits hn hs hx hz) (reservePos _ _ _ _)
  have h (y : Pt) : ¬ Hit x y z := by
    rintro ⟨_,_,ha,hb,hc⟩
    unfold short at ha
    linarith
  simp only [held,if_neg he,ind,if_neg (h _),mul_zero,sum_zero,le_refl]

/-- Bond weight minus the missing-edge credit. Exactly at the cutoff
the weight is D, so this correction vanishes. -/
def correction (s : ℝ) :=
  if s < (131/100:ℝ)^2 then
    (if s < (93/100:ℝ)^2 then 32 else 36) * penal Real.sqrt s - Dcost
  else 0

def bondPay (E : Pt → Pt → Prop) (x y : Pt) :=
  if x ≠ y ∧ E x y then correction (d2 x y) else 0

def blocked (X : Config ℝ) (x y : Pt) :=
  x ≠ y ∧ short x y ∧ ¬ Gabriel X x y

def added (X : Config ℝ) (E : Pt → Pt → Prop) (x y : Pt) :=
  blocked X x y ∧ E x y ∧ d2 x y < (131/100:ℝ)^2

/-- Tangency of r⁴ at 4/3 gives a uniform saving on a short edge
outside the strict diameter-disc graph. -/
theorem correction_negative {s : ℝ} (hs : 1 ≤ s) (hu : s < (131/100:ℝ)^2) :
    correction s ≤ -(11/250) := by
  let r := Real.sqrt s
  have hr : 1 ≤ r := by
    unfold r
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa using hs
  have hsq : r^2 = s := Real.sq_sqrt (by linarith)
  have ht : 256*(r-1) ≤ 27*r^4 := by
    rw [← sub_nonneg,show 27*r^4 - 256*(r-1) = (3*r-4)^2 * (3*r^2+8*r+16) by ring]
    positivity
  have hv := pow_le_pow_left₀ (show 0 ≤ 256*(r-1) by linarith) ht 2
  have hp : 0 < s^4 := by positivity
  have hh : 36*(Real.sqrt s - 1)^2 ≤ 401/1000*s^4 := by
    rw [← show r^8 = s^4 from by rw [show 8 = 2*4 from rfl,pow_mul,hsq]]
    change 36*(r-1)^2 ≤ _
    linarith only [hv,pow_nonneg (by linarith : 0 ≤ r) 8]
  rw [correction,if_pos hu,if_neg (show ¬s < (93/100:ℝ)^2 by linarith),
    penal,← mul_div_assoc,Dcost]
  linarith only [(div_le_iff₀ hp).mpr hh]

theorem blocked_window (hs : Loose X) (hx : x ∈ X) (hy : y ∈ X)
    (hh : blocked X x y) :
    (12091/10000:ℝ)^2 ≤ d2 x y ∧
    penal Real.sqrt (d2 x y/2) ≤ debit Real.sqrt X x y + debit Real.sqrt X y x := by
  obtain ⟨z,hz,h|h⟩ := blockedShort hh.1 hh.2.1 hh.2.2
  · obtain ⟨hl,ht⟩ := debitCover realField hs hx hy hz h
    exact ⟨by linarith,ht.trans (le_add_of_nonneg_right (debitPos _ _ _ _))⟩
  obtain ⟨hl,ht⟩ := debitCover realField hs hy hx hz h
  rw [distSymm y x] at hl ht
  exact ⟨by linarith,ht.trans (le_add_of_nonneg_left (debitPos _ _ _ _))⟩

theorem blocked_margin {J : KernelData B} (hm : Margin J) (hs : Loose X)
    (hx : x ∈ X) (hy : y ∈ X) (hh : blocked X x y) :
    J.kernel x y + 1/18000 ≤ pair B x y + debit Real.sqrt X x y + debit Real.sqrt X y x := by
  obtain ⟨hl,ht⟩ := blocked_window hs hx hy hh
  have hu := hh.2.1
  unfold short at hu
  have hd : d2 x y ≤ (131/100:ℝ)^2 := by linarith
  have he := hm (by linarith : (855/1000:ℝ)^2 ≤ d2 x y) hd
  have h9 : d2 x y ^ 4 ≤ 9 := (pow_le_pow_left₀ (by linarith) hd 4).trans (by norm_num)
  have ha := le_of_mul_le_mul_left (le_trans
    (show d2 x y ^ 4*(1/18000) ≤ (1/2000:ℝ) by linarith) he)
    (pow_pos (by linarith : 0 < d2 x y) 4)
  rw [pair,if_neg hh.1,KernelData.kernel]
  linarith only [ha,ht]

end PlanarLJ.Cap
