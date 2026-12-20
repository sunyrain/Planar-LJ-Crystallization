import InterpRates
import NumCeil
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def XdenB (k t : BallR) := (squareB βB).mul ((squareB k).add (squareB t))
def XB (k t : BallR) := (BallR.constant 1).div (XdenB k t)
def slopeSqB (k v t : BallR) :=
  (squareB πB).mul ((squareB v).add
    (((BallR.frac 4 3).sub ((twoB k).mul v)).mul (XB k t)))
def driftB (k v t : BallR) := πB.mul (v.sub (k.mul (XB k t)))
def bandOK (k v l h : BallR) :=
  (XdenB k l).apart && (XdenB k h).apart && (driftB k v h).safe && (driftB k v h).neg.pos

variable {B : Bulk ℝ} {k v s t : ℝ} {a b l h : BallR}

theorem X_ok (hb : B.correct) (ha : a.Holds k) (ht : h.Holds t) (he : (XdenB a h).apart = true) :
    (XB a h).Holds (X B.b k t) :=
  BallR.one.div ((square_ok (beta_ok hb)).mul ((square_ok ha).add (square_ok ht))) he

theorem slope_ok (hb : B.correct) (ha : a.Holds k) (hv : b.Holds v) (ht : h.Holds t)
    (he : (XdenB a h).apart = true) : (slopeSqB a b h).Holds (slopeSq B.b k v t) := by
  have hc : (BallR.frac 4 3).Holds (4/3) := by
    simpa only [Nat.cast_ofNat] using BallR.ratio 4 (by decide : 0 < 3)
  exact (square_ok pi_ok).mul ((square_ok hv).add
    ((hc.sub ((two_ok ha).mul hv)).mul (X_ok hb ha ht he)))

theorem band_ok (hb : B.correct) (ha : a.Holds k) (hv : b.Holds v)
    (hs : l.Holds s) (ht : h.Holds t) (he : bandOK a b l h = true) :
    BandBound B.b k v s t (BallR.grid (XB a l).upperRoot)
      (BallR.grid (slopeSqB a b l).upperRoot) (Real.exp (drift B.b k v t)) ∧
    (driftB a b h).exp.Holds (Real.exp (drift B.b k v t)) := by
  simp only [bandOK,Bool.and_eq_true_iff] at he
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
  have hd := pi_ok.mul (hv.sub (ha.mul (X_ok hb ha ht h₂)))
  exact ⟨⟨BallR.sqrt_upper (X_ok hb ha hs h₁),
    BallR.sqrt_upper (slope_ok hb ha hv hs h₁),le_rfl,
    Real.exp_lt_one_iff.mpr (neg_pos.mp (hd.neg.pos h₄))⟩,hd.checked h₃⟩

def nodeCostB (A L : BallR) (n : ℤ) :=
  ((((BallR.constant 1).add (deltaB n).abs).add L).mul A).div (qB n)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 60000000 in
theorem node_checked : indices.all nodeSafe = true := by decide +kernel

theorem residue_mark {n : ℤ} (hn : n ∈ residues) : Mark n := by
  obtain ⟨h₁,h₂⟩ := residue_range hn
  rwa [Mark,Int.emod_eq_of_lt h₁ h₂]

theorem residue_safe {n : ℤ} (hn : n ∈ residues) :
    (qB n).apart = true ∧ (deltaB n).Holds (Δ n) :=
  node_safe (residue_mark hn) (List.all_eq_true.mp node_checked _ (by
    rwa [← List.mem_toFinset,indices_set]))

theorem node_cost_ok (ha : a.Holds k) (hb : b.Holds v) {n : ℤ} (hn : n ∈ residues) :
    (nodeCostB a b n).Holds (weightCost k v n) := by
  obtain ⟨hq,hd⟩ := residue_safe hn
  exact (((BallR.one.add hd.abs).add hb).mul ha).div (qB_ok (residue_mark hn)) hq

def earlyB (A L r : BallR) (i : Fin 10) :=
  (nodeCostB A L (early i)).mul (r.power (early i).toNat)

def windowB (A L r : BallR) (i : Fin 36) :=
  if Active i then (nodeCostB A L (((i.val:ℤ)+25)%36)).mul (r.power (i.val+25))
  else BallR.constant 0

def finiteCostB (A L r : BallR) := foldR (List.finRange 10) (earlyB A L r)
def denomB (r : BallR) := (BallR.constant 1).sub (r.power 36)
def tailCostB (A L r : BallR) := (foldR (List.finRange 36) (windowB A L r)).div (denomB r)

theorem fold_fin {N : ℕ} (f : Fin N → BallR) (g : Fin N → ℝ) (he : ∀ i, (f i).Holds (g i)) :
    (foldR (List.finRange N) f).Holds (∑ i, g i) := by
  have ht := foldR_sum (List.nodup_finRange N) f g (fun i _ => he i)
  simpa using ht

theorem finiteCost_ok (ha : a.Holds k) (hb : b.Holds v) (hr : h.Holds t) :
    (finiteCostB a b h).Holds (finiteCost (weightCost k v) t) :=
  fold_fin _ _ fun i => (node_cost_ok ha hb (early_data i).2.2).mul (hr.power _)

theorem tailCost_ok (ha : a.Holds k) (hb : b.Holds v) (hr : h.Holds t)
    (he : (denomB h).apart = true) :
    (tailCostB a b h).Holds (tailCost (weightCost k v) t) := by
  apply BallR.Holds.div _ (BallR.one.sub (hr.power 36)) he
  apply fold_fin
  intro i
  unfold windowB window
  split
  · rename_i hi
    exact (node_cost_ok ha hb hi).mul (hr.power _)
  exact BallR.zero

end Interpolation

end PlanarLJ.Spectral
