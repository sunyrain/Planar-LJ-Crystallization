import CapBond
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {Y : Layer} {J : KernelData B} {X : Config ℝ}

variable {E : Pt → Pt → Prop}

theorem reserve_total (K : Comparison B Real.sqrt) (hn : X.Nodup) (hs : Loose X) :
    32*total2 X (reserve Real.sqrt X) ≤ 2*delta B X := by
  unfold delta
  linarith only [reducedDefectBound realField K hn hs,K.positive X hn,
    mul_nonneg (Dpos (R := ℝ)).le (sub_nonneg.mpr (gabrielBound X hn))]

theorem graph_one (hb : B.correct) (hm : Margin J) (hn : X.Nodup)
    (hs : Loose X) (hE : Extends X E) {x : Pt} (hx : x ∈ X) :
    graphPay X E x + vsum X (debit Real.sqrt X x)/2 -
    vsum X (fun y => debit Real.sqrt X y x)/2 ≤
      vsum X (pair B x)/2 - eStar B - vsum X (J.kernel x)/2 := by
  have h := sumCompare X
    (fun y => J.kernel x y + diagPay B x y + adjustment X E x y + 4*held X x y)
    (fun y => pair B x y + debit Real.sqrt X x y + debit Real.sqrt X y x)
    (fun y hy => bond_balance hb hm hs hE hx hy)
  simp only [sum_add,sum_mul,diagRow B hn hx] at h
  unfold graphPay
  linarith only [h,debit_limit hn hs hx]

/-- Summing cancels the oriented debits exactly. This statement does
not need planarity, Euler's formula or symmetry of E. -/
theorem graph_bound (hb : B.correct) (hm : Margin J) (hn : X.Nodup)
    (hs : Loose X) (hE : Extends X E) :
    total2 X J.kernel / 2 + vsum X (graphPay X E) ≤ delta B X := by
  have h := sumCompare X
    (fun x => graphPay X E x + 1/2 * vsum X (debit Real.sqrt X x) -
      1/2 * vsum X (fun y => debit Real.sqrt X y x))
    (fun x => 1/2 * vsum X (pair B x) - eStar B - 1/2 * vsum X (J.kernel x))
    (fun x hx => by linarith only [graph_one hb hm hn hs hE hx])
  simp only [sum_add,sum_mul,sumSub,sumConst] at h
  unfold total2 delta energy
  linarith only [h,sum_switch X X (debit Real.sqrt X)]

private theorem cheap (Y : Layer) (χ : Cut) (x y : Pt) :
    χ.f (Y.point y)^2 * debit Real.sqrt Y.X x y ≤
      (χ.f (Y.point x)^2+3*χ.L*Y.ε)*debit Real.sqrt Y.X x y := by
  by_cases he : short x y
  · have hd : dist (Y.point x) (Y.point y) ≤ 1.31*Y.ε := by
      have hh := (distance_bounds (Y.point x) (Y.point y)).1
      have eq : d2 (Y.point x) (Y.point y) = Y.ε^2 * d2 x y := by
        simp only [Layer.point,d2,norm2,csub,scale,dot]
        ring
      rw [eq] at hh
      unfold short at he
      nlinarith only [hh,mul_le_mul_of_nonneg_left he (sq_nonneg Y.ε),Y.pos]
    have hj := (χ.lip (Y.point x) (Y.point y)).trans
      (mul_le_mul_of_nonneg_left hd χ.nonneg)
    have h : χ.f (Y.point y) - χ.f (Y.point x) ≤ 1.31*χ.L*Y.ε := by
      linarith only [(abs_le.mp hj).1]
    have hl := mul_le_mul h (show χ.f (Y.point y)+χ.f (Y.point x) ≤ 2 by
      linarith only [(χ.range (Y.point x)).2,(χ.range (Y.point y)).2])
      (add_nonneg (χ.range _).1 (χ.range _).1)
      (mul_nonneg (mul_nonneg (by norm_num) χ.nonneg) Y.pos.le)
    apply mul_le_mul_of_nonneg_right _ (debitPos _ _ _ _)
    linarith only [hl,mul_nonneg χ.nonneg Y.pos.le]
  have hz : debit Real.sqrt Y.X x y = 0 := by
    unfold debit
    rw [← sum_zero Y.X]
    apply vsumCongr
    intro z _
    rw [ind,if_neg (show ¬Hit x y z from fun h => he h.2.2.1),mul_zero]
  rw [hz,mul_zero,mul_zero]

private theorem transport (Y : Layer) (χ : Cut) :
    vsum Y.X (fun x => χ.f (Y.point x)^2 * vsum Y.X (fun y => debit Real.sqrt Y.X y x)) ≤
      vsum Y.X (fun x => χ.f (Y.point x)^2 * vsum Y.X (debit Real.sqrt Y.X x)) +
      3*χ.L*Y.ε*total2 Y.X (debit Real.sqrt Y.X) := by
  have ht := sumCompare Y.X
    (fun x => vsum Y.X (fun y => χ.f (Y.point y)^2 * debit Real.sqrt Y.X x y))
    (fun x => vsum Y.X (fun y =>
      (χ.f (Y.point x)^2+3*χ.L*Y.ε)*debit Real.sqrt Y.X x y))
    (fun x _ => sumCompare _ _ _ (fun y _ => cheap Y χ x y))
  rw [sum_switch _ _ (fun x y => χ.f (Y.point y)^2 * debit Real.sqrt Y.X x y)] at ht
  simp only [sum_mul,add_mul,sum_add] at ht
  exact ht

/-- The same charges with a spatial cutoff cost O(ε² Δ Lip χ). -/
theorem graph_floor (hb : B.correct) (hm : Margin J) (hs : Loose Y.X)
    (hE : Extends Y.X E) (χ : Cut) :
    Y.ε * act Y χ (graphPay Y.X E) ≤
      Y.rest J χ + 3/16*χ.L*Y.ε^2*delta B Y.X := by
  let f (x : Pt) := χ.f (Y.point x)^2
  have h := sumCompare Y.X (fun x =>
      f x*graphPay Y.X E x + 1/2 * (f x*vsum Y.X (debit Real.sqrt Y.X x)) -
      1/2*(f x*vsum Y.X (fun y => debit Real.sqrt Y.X y x)))
    (fun x => f x*(vsum Y.X (pair B x)/2-eStar B) - 1/2*(f x*vsum Y.X (J.kernel x)))
    (fun x hx => by
      have hu := mul_le_mul_of_nonneg_left
        (graph_one hb hm Y.sep.1 hs hE hx) (show 0 ≤ f x from sq_nonneg _)
      change f x*(_ + _ - _) ≤ f x*(_ - vsum Y.X (J.kernel x)/2) at hu
      linarith only [hu])
  simp only [sum_mul,sum_add,sumSub] at h
  have hrow : Y.row J χ = Y.ε/2*vsum Y.X (fun x => f x * vsum Y.X (J.kernel x)) := by
    unfold Layer.row weightedRow total
    congr 1
    apply vsumCongr
    intro x _
    rw [← sum_mul]
    exact vsumCongr _ (fun _ _ => mul_comm _ _)
  have hd : 16 * total2 Y.X (debit Real.sqrt Y.X) ≤ 2*delta B Y.X := by
    linarith only [lossTotal Y.sep.1 hs Real.sqrt,reserve_total (J.comparison hb) Y.sep.1 hs]
  rw [Layer.rest,hrow]
  unfold act Layer.testEnergy
  unfold f at *
  linarith only [mul_le_mul_of_nonneg_left h Y.pos.le,
    mul_le_mul_of_nonneg_left (transport Y χ) Y.pos.le,
    mul_le_mul_of_nonneg_left hd (mul_nonneg χ.nonneg (sq_nonneg Y.ε))]

end PlanarLJ.Cap
