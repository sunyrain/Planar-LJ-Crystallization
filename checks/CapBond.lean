import CapGraph
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Classical
variable {B : Bulk ℝ} {X : Config ℝ} {x y : Pt} {J : KernelData B}
  {E : Pt → Pt → Prop}

/-- The only edge inclusion needed for the comparison. -/
def Extends (X : Config ℝ) (E : Pt → Pt → Prop) :=
  ∀ x ∈ X, ∀ y ∈ X, Gabriel X x y → E x y

/-- Correction to 3D per site, counted once per unordered pair. -/
def adjustment (X : Config ℝ) (E : Pt → Pt → Prop) (x y : Pt) :=
  bondPay E x y + ind (blocked X x y) / 18000 + 11/250 * ind (added X E x y)

def graphPay (X : Config ℝ) (E : Pt → Pt → Prop) (x : Pt) :=
  3*Dcost + vsum X (adjustment X E x)/2

private theorem beyond_cutoff (hh : ¬ blocked X x y) (hd : (131/100:ℝ)^2 ≤ d2 x y) :
    adjustment X E x y = 0 ∧ held X x y = 0 := by
  simp [adjustment,bondPay,correction,hd.not_gt,ind,hh,added,
    held,(show ¬ d2 x y < (93/100:ℝ)^2 by linarith)]

theorem bond_balance (hb : B.correct) (hm : Margin J) (hs : Loose X)
    (hE : Extends X E) (hx : x ∈ X) (hy : y ∈ X) :
    J.kernel x y + diagPay B x y + adjustment X E x y + 4*held X x y ≤
      pair B x y + debit Real.sqrt X x y + debit Real.sqrt X y x := by
  have h0 := debitPos Real.sqrt X x y
  have h1 := debitPos Real.sqrt X y x
  let K := J.comparison hb
  by_cases hn : x = y
  · subst y
    have hg : ¬ Gabriel X x x := fun h => h.1 rfl
    have hk : J.kernel x x = -2*eStar B-6*Dcost := K.diagonal x
    simp only [hk,diagPay,if_true,adjustment,bondPay,blocked,added,ne_eq,
      not_true_eq_false,false_and,ind,if_false,held,reserve,if_neg hg,ite_self,pair]
    linarith only [h0]
  rw [diagPay,if_neg hn,add_zero]
  by_cases hh : blocked X x y
  · have h := blocked_margin hm hs hx hy hh
    have hd := (blocked_window hs hx hy hh).1
    rw [held,if_neg (show ¬d2 x y < (93/100:ℝ)^2 by linarith)]
    by_cases he : E x y
    · by_cases hu : d2 x y < (131/100:ℝ)^2
      · have ha : added X E x y := ⟨hh,he,hu⟩
        rw [adjustment,ind,if_pos hh,ind,if_pos ha,bondPay,if_pos ⟨hn,he⟩]
        linarith only [h,correction_negative (by linarith : 1 ≤ d2 x y) hu]
      simp only [adjustment,bondPay,if_pos (And.intro hn he),correction,
        ind,if_pos hh,added,hu,and_false,if_false]
      linarith only [h]
    simp only [adjustment,bondPay,he,and_false,if_false,ind,if_pos hh,added,false_and]
    linarith only [h]
  by_cases hu : (131/100:ℝ)^2 ≤ d2 x y
  · obtain ⟨ha,hc⟩ := beyond_cutoff (E := E) hh hu
    rw [ha,hc]
    have hf : J.kernel x y ≤ pair B x y := K.far x y (by linarith)
    linarith only [hf,h0,h1]
  have ht : short x y := by unfold short; linarith
  have hg : Gabriel X x y := of_not_not fun h => hh ⟨hn,ht,h⟩
  have he := hE x hx y hy hg
  have hk : 36*penal Real.sqrt (d2 x y) ≤ Dcost + pair B x y - J.kernel x y :=
    K.first x y (hs x hx y hy hn) ht
  have ha : ¬added X E x y := fun h => hh h.1
  rw [adjustment,bondPay,if_pos ⟨hn,he⟩,ind,if_neg hh,ind,if_neg ha,
    correction,if_pos (lt_of_not_ge hu),held,reserve,if_pos hg]
  split <;> linarith only [hk,h0,h1]

end PlanarLJ.Cap
