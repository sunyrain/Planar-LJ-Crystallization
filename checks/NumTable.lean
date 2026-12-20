import NumPrices
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Upper roundings in units of 10⁻²⁸. Check them once before forming
the 23 different linear combinations. -/
def bandUnits : Bool → List ℕ
  | false => [41916380794281511129508018,97465398164793361353388635,301162370640479957112221769,995069248591128356689043455,
    3033053263772495518051884991,7953542013405145892875806982,17673176755399679363952930611,33800840686033623666394340911,
    57519567390261094125327006853,91213418328170053237018307615,142184245615777157542622520844,227399132044944393031383654494,
    377716401150809569250033489937,645618630459281061331052051062,1166287142151060454708257984230]
  | true => [1,1,1,1,
    1,1,1,1,
    1,1647,108828546,1174105707529,
    2974885357404678,2322556039581820010,688970452261662385093]

def pointUnits : Bool → List ℕ
  | true => [1,1,1,1,
    1,1,1,1,
    1,1,1,314,
    1118764,1671006901,1142917495467,390536112706440]
  | false => [1,1,1,1,
    1,1,1,1,
    1,1,1449,96420987,
    1047565102951,2672390165096385,2099874630042167879,626653224777031355757]

def bandMax (tail : Bool) (j : ℕ) := (bandUnits tail).getD j 0 * 10^22
def pointMax (fast : Bool) (j : ℤ) := (pointUnits fast).getD j.natAbs 0 * 10^22

def checkedPrice (p : Bool × BallR) (u : ℕ) := p.1 && decide (p.2.mag ≤ u)
def bandsCorrect (tail : Bool) :=
  (List.range 15).all fun j => checkedPrice (bandPrice tail j) (bandMax tail j)
def pointsCorrect (fast : Bool) :=
  freqs.all fun j => checkedPrice (pointPrice fast j) (pointMax fast j)

set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

theorem bands_correct (tail : Bool) : bandsCorrect tail = true := by
  cases tail <;> decide +kernel

theorem points_correct (fast : Bool) : pointsCorrect fast = true := by
  cases fast <;> decide +kernel

theorem checked_price {p : Bool × BallR} {u : ℕ} (he : checkedPrice p u = true) :
    p.1 = true ∧ charge p ≤ BallR.grid u := by
  obtain ⟨ht,hu⟩ := Bool.and_eq_true_iff.mp he
  exact ⟨ht,div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (of_decide_eq_true hu)) BallR.positive.le⟩

theorem band_price (b : Bool) {j : ℕ} (hj : j < 15) :
    (bandPrice b j).1 = true ∧ charge (bandPrice b j) ≤ BallR.grid (bandMax b j) :=
  checked_price (List.all_eq_true.mp (bands_correct b) j (List.mem_range.mpr hj))

theorem point_price (b : Bool) {j : ℤ} (hj : j ∈ modes) :
    (pointPrice b j).1 = true ∧ charge (pointPrice b j) ≤ BallR.grid (pointMax b j) :=
  checked_price (List.all_eq_true.mp (points_correct b) j (by
    rwa [← List.mem_toFinset,freqs_set]))

end Interpolation

end PlanarLJ.Spectral
