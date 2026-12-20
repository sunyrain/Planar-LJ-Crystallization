import NumBand
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Only one computation per band is needed. It applies independently
of the starting node and the signs of the frequencies. -/
def price (tail : Bool) (k l h : BallR) :=
  let v := if tail then σB else τB
  let A := BallR.exactGrid (XB k l).upperRoot
  let L := BallR.exactGrid (slopeSqB k v l).upperRoot
  let r := (driftB k v h).exp
  (bandOK k v l h && (!tail || (denomB r).apart),
    if tail then tailCostB A L r else finiteCostB A L r)

def charge (p : Bool × BallR) := BallR.grid p.2.mag

variable {B : Bulk ℝ} {k s t u : ℝ} {a l h : BallR}

theorem price_finite (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*0.54)
    (ha : a.Holds k) (hs : l.Holds s) (ht : h.Holds t) (hu : |s| ≤ |u| ∧ |u| ≤ |t|)
    (he : (price false a l h).1 = true) :
    Column (finiteRows.atFreq B.b k u) (charge (price false a l h)) := by
  obtain ⟨hm,hr⟩ := band_ok hb ha tau_ok hs ht (Bool.and_eq_true_iff.mp he).1
  exact (hm.finite hb hk hv hu).mono (BallR.upper
    (finiteCost_ok (BallR.grid_ok _) (BallR.grid_ok _) hr))

theorem price_tail (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*0.34)
    (ha : a.Holds k) (hs : l.Holds s) (ht : h.Holds t) (hu : |s| ≤ |u| ∧ |u| ≤ |t|)
    (he : (price true a l h).1 = true) :
    Column (tailRows.atFreq B.b k u) (charge (price true a l h)) := by
  obtain ⟨he,hd⟩ := Bool.and_eq_true_iff.mp he
  simp only [Bool.not_true,Bool.false_or] at hd
  obtain ⟨hm,hr⟩ := band_ok hb ha sigma_ok hs ht he
  exact (hm.tail hb hk hv hu).mono (BallR.upper
    (tailCost_ok (BallR.grid_ok _) (BallR.grid_ok _) hr hd))

def bandPrice (tail : Bool) (j : ℕ) :=
  price tail σB (freqB j) (freqB (j+1 : ℕ))

def pointPrice (fast : Bool) (j : ℤ) :=
  price true (if fast then τB else σB) (freqB j) (freqB j)

end Interpolation

end PlanarLJ.Spectral
