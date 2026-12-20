import CapCountBase
import CapFanAngle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Classical PlanarLJ.LocalEnergy


namespace Charge

variable {M : Mesh} {a b c x : Pt} {s : Sector}

def sound (s : Sector) : Prop :=
  leftOf s.x s.y s.z ∧ bond s.x s.y ∧ bond s.y s.z ∧ bond s.z s.x

/-- Charge an incomplete turn to its starting bond. At a vertex
without bonds we charge by angle instead. -/
def bill (s : Sector) : ℝ :=
  if sound s then 0 else if bond s.x s.y then gamma else
    if bond s.z s.x then 0 else gamma/2 * s.α

def due (x : Pt) (s : Sector) := if x = s.x then bill s else 0

def credit (x : Pt) (s : Sector) := if sound s then s.weight x else 0

theorem gamma_pos : 0 < gamma := (show (0:ℝ) < 1/326 by norm_num).trans constants.1

theorem gamma_le : gamma ≤ Dcost/8 := by norm_num [gamma,Dcost]

theorem rev_bond (h : bond a b) : bond b a := by
  rw [bond,distSymm]
  exact h

theorem long_unbond (h : 21/10 ≤ len a b) : ¬bond a b := by
  intro hb
  linarith only [h,bond_short hb]

theorem range (s : Sector) (h : s.α ∈ Set.Icc (0:ℝ) 2) :
    0 ≤ bill s ∧ bill s ≤ gamma := by
  have h₁ := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ gamma/2 by
    exact div_nonneg gamma_pos.le (by norm_num))
  have h₂ := mul_nonneg (show 0 ≤ gamma/2 from div_nonneg gamma_pos.le (by norm_num)) h.1
  unfold bill
  split_ifs <;> constructor <;> linarith only [gamma_pos,h₁,h₂]

theorem angles (hs : s ∈ M.sectors) : s.α ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hs
  cases t with
  | triangle a b c =>
    simp [Tile.sectors] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨(ratio_bounds a b c).1,(ratio_bounds a b c).2.trans (by norm_num)⟩
    · exact ⟨(ratio_bounds b c a).1,(ratio_bounds b c a).2.trans (by norm_num)⟩
    exact ⟨(ratio_bounds c a b).1,(ratio_bounds c a b).2.trans (by norm_num)⟩
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp ht
    change 2-ratio a b c ∈ Set.Icc (0:ℝ) 2
    constructor <;> linarith only [(ratio_bounds a b c).1,(ratio_bounds a b c).2]

theorem paid (s : Sector) (h : 0 ≤ s.α) (x : Pt) : credit x s ≤ s.weight x := by
  unfold credit Sector.weight
  split_ifs <;> linarith only [h]

def corner (a b c : Pt) : Sector := ⟨a,b,c,ratio a b c⟩

theorem bill_range (a b c : Pt) : 0 ≤ bill (corner a b c) ∧ bill (corner a b c) ≤ gamma :=
  range _ ⟨(ratio_bounds a b c).1,(ratio_bounds a b c).2.trans (by norm_num)⟩

/-- Every charge in a triangle is bounded by a quarter of its
incoming and opposite tolls. Two charges can use each toll. -/
theorem quarter (h : leftOf a b c) :
    bill (corner a b c) ≤ (toll c a + toll b c)/4 := by
  have hu := (bill_range a b c).2
  by_cases hc : bond c a
  · by_cases hb : bond b c
    · have he : bill (corner a b c) = 0 := by
        by_cases ha : bond a b <;> simp [bill,corner,sound,h,ha,hb,hc]
      rw [he]
      exact div_nonneg (add_nonneg (toll_nonneg c a) (toll_nonneg b c)) (by norm_num)
    have hp : 0 < len b c := Real.sqrt_pos.mpr (squarePos b c (leftNeq (leftCyc h)))
    linarith only [hu,toll_bad hp hb,toll_nonneg c a]
  have hp : 0 < len c a :=
    Real.sqrt_pos.mpr (squarePos c a (leftNeq (leftCyc (leftCyc h))))
  linarith only [hu,toll_bad hp hc,toll_nonneg b c]

theorem full (h : leftOf a b c) :
    bill (corner a b c) + bill (corner b c a) + bill (corner c a b) ≤
      (whole a b c).mass := by
  rw [whole,Piece.face_mass (ratio_sum h)]
  linarith only [quarter h,quarter (leftCyc h),quarter (leftCyc (leftCyc h))]

theorem pair (h : leftOf a b c) (ha : len a b ≤ 21/10)
    (hb : 21/10 ≤ len b c) (hc : 21/10 ≤ len c a) :
    bill (corner a b c) + bill (corner b c a) ≤ (joined a b c).mass := by
  have hp := Piece.side_mass (a:=a) (b:=b) (shape_joined h ha hb hc).2.2.2
  unfold joined
  linarith only [(bill_range a b c).2,(bill_range b c a).2,hp,
    gamma_le,gamma_pos,toll_nonneg a b]

theorem single (ha : 21/10 ≤ len a b) (hc : 21/10 ≤ len c a) :
    bill (corner a b c) ≤ (alone a b c).mass := by
  simp only [bill,corner,sound,long_unbond ha,long_unbond hc,and_false,if_false,
    alone,Piece.mass,Piece.raw,Piece.tally,mul_one]
  rw [mul_comm (ratio a b c)]
  exact mul_le_mul_of_nonneg_right (by linarith only [gamma_le,gamma_pos]) (ratio_bounds a b c).1

theorem rim (a b c : Pt) :
    bill ⟨a,b,c,2-ratio a b c⟩ ≤ (outer a b c).mass := by
  have hh : (2-ratio a b c) ∈ Set.Icc (0:ℝ) 2 := by
    constructor <;> linarith only [(ratio_bounds a b c).1,(ratio_bounds a b c).2]
  apply (range ⟨a,b,c,2-ratio a b c⟩ hh).2.trans
  apply le_trans _ (Piece.hull_mass (a:=a) (b:=b) (c:=c) (shape_outer a b c))
  linarith only [gamma_le,gamma_pos,toll_nonneg a b,toll_nonneg c a]

end Charge

end PlanarLJ.Cap.Count
