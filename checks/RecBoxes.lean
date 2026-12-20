import RecLayout
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

variable {J : ℕ} {ε : ℝ} {D : Layout B P J ε}
namespace Layout.Placement
variable (A : D.Placement T) {i j : Slot P} {x y : Pt}

def legal (i : Slot P) :=
  ∀ w ∈ P.F, w ≠ i.1.val → dot (A.z i) w ≤ T*P.c w-4*D.L

def box (i : Slot P) (x : Pt) := inSquare i.1.val (D.p i.1).l (csub x (A.z i))

def wide (i : Slot P) (x : Pt) :=
  |dot x i.1.val-dot (A.z i) i.1.val| ≤ (D.p i.1).l/2+(D.p i.1).m ∧
  |cross i.1.val x-cross i.1.val (A.z i)| ≤ (D.p i.1).l/2+(D.p i.1).m

theorem coordinates (i : Slot P) (x : Pt) :
    A.box i x ↔ inInterval (D.p i.1).l (dot x i.1.val-dot (A.z i) i.1.val) ∧
      inInterval (D.p i.1).l (cross i.1.val x-cross i.1.val (A.z i)) := by
  unfold box inSquare
  rw [show dot (csub x (A.z i)) i.1.val = dot x i.1.val - dot (A.z i) i.1.val by
    unfold dot csub; ring,show cross i.1.val (csub x (A.z i)) =
      cross i.1.val x-cross i.1.val (A.z i) by unfold cross csub; ring]

theorem near_box (hx : A.box i x) (hd : d2 x y ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m) :
    A.wide i y := by
  obtain ⟨⟨a,b⟩,c,d⟩ := (A.coordinates i x).mp hx
  obtain ⟨h,k⟩ := projections (frame (P.normal _ i.1.property)) (by positivity) hd
  unfold wide
  simp only [abs_le]
  constructor <;> constructor <;> linarith only [a,b,c,d,h,k]

theorem inside (hx : A.box i x) : A.wide i x :=
  A.near_box hx (by simpa [d2,csub,dot,norm2] using mul_self_nonneg ((D.p i.1).m:ℝ))

theorem clear (hi : A.legal i) (hx : A.wide i x) {w : Pt} (hw : w ∈ P.F)
    (hne : w ≠ i.1.val) : dot x w ≤ T*P.c w-2*D.L := by
  have h := same_frame (P.normal _ i.1.property) (a := (D.p i.1).l/2+(D.p i.1).m)
    (by have := D.large i.1; have := (D.p i.1).size.mlo; linarith) hx.1 hx.2 (P.normal _ hw)
  linarith only [(abs_le.mp h).2,hi _ hw hne,(D.p i.1).size.long,D.bound i.1]

private theorem order {v : Face P} {a b : ℤ} (hab : a < b)
    (h : A.wide (v,a) x) (k : A.wide (v,b) x) : False := by
  have he : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
  have hl := mul_le_mul_of_nonneg_right he (D.positive v).le
  have ha := A.tangent (v,a)
  have hb := A.tangent (v,b)
  simp only [wide,abs_le,mid] at h k ha hb
  linarith only [h.2,k.2,ha,hb,hl,show D.step v = (D.p v).l + 4*(D.p v).m from rfl,
    (D.p v).size.mlo]

theorem unique_box (hi : A.legal i) (h : A.wide i x) (k : A.wide j x) : i = j := by
  have he : j.1.val = i.1.val := by
    by_contra hn
    linarith only [A.clear hi h j.1.property hn,(A.normal j).1,
      (abs_le.mp k.1).1,D.bound j.1,(D.p j.1).size.long,D.long]
  obtain ⟨v,a⟩ := i
  obtain ⟨w,b⟩ := j
  obtain rfl : w = v := Subtype.ext he
  rcases lt_trichotomy a b with h'|h'|h'
  · exact (A.order h' h k).elim
  · rw [h']
  · exact (A.order h' k h).elim

open Set
/-- Each panel buys a rectangle in the layer between two homothetic
polygons. No enumeration of vertices or external angle bound is needed. -/
def belt (D : Layout B P J ε) (T : ℝ) (i : Slot P) :=
  coord i.1.val ⁻¹' (Ioc (D.mid i-(D.p i.1).l/2) (D.mid i+(D.p i.1).l/2) ×ˢ
    Ioc ((T-1)*P.c i.1.val) (T*P.c i.1.val))

theorem belt_wide (i : Slot P) (hx : x ∈ belt D T i) : A.wide i x := by
  simp only [belt,Set.mem_preimage,Set.mem_prod,Set.mem_Ioc,coord_fst,
    show (coord i.1.val x).2 = dot x i.1.val from rfl] at hx
  unfold wide
  simp only [abs_le]
  constructor <;> constructor <;> linarith only [hx,A.normal i,A.tangent i,
    D.large i.1,(D.p i.1).size.mlo,(P.price _ i.1.property).2]

theorem belt_in (hi : A.legal i) (hx : x ∈ belt D T i) :
    x ∈ dilateP P T \ dilateP P (T-1) := by
  have h : (T-1)*P.c i.1.val < dot x i.1.val ∧ dot x i.1.val ≤ T*P.c i.1.val := hx.2
  refine ⟨?_,fun hn => h.1.not_ge (hn _ i.1.property)⟩
  intro w hw
  by_cases he : w = i.1.val
  · rw [he]; exact h.2
  linarith only [A.clear hi (A.belt_wide _ hx) hw he,D.long]

end Layout.Placement
end PlanarLJ.Recovery
