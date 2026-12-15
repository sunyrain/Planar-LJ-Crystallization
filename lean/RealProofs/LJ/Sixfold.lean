import LJ.SpinSum
import LJ.ScaleRoot
/-! Symmetry of finite-side infima, their liminf and W under the actual cell definition.
The last results isolate the rectangle argument in Section 5.4. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem spunCostLe {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} {X : Config R} (hx : admissibleCell B root ν l X)
    {u v : R} (hu' : limit (cellPartial B ν l X) u)
    (hv' : limit (cellPartial B (spin B.b ν) l (X.map (spin B.b))) v) : v ≤ u := by
  apply Classical.byContradiction
  intro hn
  have hd : 0 < (v-u)/2 := Compact.halfPos (by grind)
  obtain ⟨i,hi⟩ := hu' _ hd
  obtain ⟨i',hi'⟩ := hv' _ hd
  obtain ⟨a,ha⟩ := hr.2.1 (8*(l*l + alpha B + 1))
  let j := i+a
  have hj := le_trans (Preorder.le_of_lt ha) (natOrder (by unfold j; omega : a ≤ j))
  obtain ⟨m,hm⟩ := spunWithin hb.2.1 j
  have h1 := close_upper (hi j (by unfold j; omega))
  have h2 := close_lower (hi' (i'+m) (by omega))
  have h3 := spunPartialLe hb hu hx hj (hm (i'+m) (by omega))
  have h4 := twiceHalf (v-u)
  grind

theorem spunInfLe {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l u v : R} (h : cellInf B root ν l u)
    (hh : cellInf B root (spin B.b ν) l v) : v ≤ u := by
  apply infLower h.2
  rintro q ⟨X,hX,hq⟩
  have hx := spinAdmissible hb hX
  obtain ⟨p,hp⟩ := hh.1 _ hx
  exact le_trans (hh.2.1 p ⟨_,hx,hp⟩) (spunCostLe hr hb hu hX hq hp)

theorem spunTensionLe {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {u v : R} (h : tension B root ν u)
    (hh : tension B root (spin B.b ν) v) : v ≤ u := by
  obtain ⟨f,⟨i,hi,hi'⟩,hf⟩ := h
  obtain ⟨g,⟨j,_,hj'⟩,hg⟩ := hh
  obtain ⟨L,h1,h2⟩ := commonTail i j
  apply liminfLe (M := L) hg hf
  intro l hl
  have hp : 0 < l := by grind
  apply posCancel hp
  dsimp only
  rw [divCancel _ _ hp,divCancel _ _ hp]
  exact spunInfLe hr hb hu (hi' l (le_trans h1 hl)) (hj' l (le_trans h2 hl))

theorem sixfoldEquality {b : R} (hb : 4*b*b = 3) (c : P R → R)
    (h : ∀ x, unit x → c (spin b x) ≤ c x) {x : P R} (hu : unit x) :
    c (spin b x) = c x ∧ c (opp x) = c x := by
  have ht : ∀ y, unit y → c (opp y) ≤ c (spin b y) := by
    intro y hy
    rw [← spinThree hb y]
    exact le_trans (h _ (spinUnit hb (spinUnit hb hy))) (h _ (spinUnit hb hy))
  have ho : unit (opp x) := by
    rw [← spinThree hb x]
    exact spinUnit hb (spinUnit hb (spinUnit hb hu))
  have h1 := h x hu
  have h2 := ht x hu
  have h3 := h _ ho
  have h4 := ht _ ho
  have he : opp (opp x) = x := by apply Prod.ext <;> simp only [opp] <;> grind
  rw [he] at h4
  grind

theorem tensionSymmetry {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) {ν : P R} (hu : unit ν) :
    c (spin B.b ν) = c ν ∧ c (opp ν) = c ν := by
  apply sixfoldEquality hb.2.1 c _ hu
  intro x hx
  exact spunTensionLe hr hb hx (hc x hx) (hc _ (spinUnit hb.2.1 hx))

theorem spinBody {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) (x : P R) :
    wulff c (spin B.b x) ↔ wulff c x := by
  constructor
  · intro hh ν hu
    have ht := hh _ (spinUnit hb.2.1 hu)
    rwa [spinDot hb.2.1,(tensionSymmetry hr hb hc hu).1] at ht
  · intro hh ν hu
    obtain ⟨y,rfl⟩ := spinOnto hb.2.1 ν
    have hy : unit y := (spinDot hb.2.1 y y).symm.trans hu
    rw [spinDot hb.2.1,(tensionSymmetry hr hb hc hy).1]
    exact hh y hy

/-- Lower and upper bounds required only on long test rectangles:
p is side length, w is the sum of the two end tensions, a is an
intermediate normalized excess. No differential estimates are presumed. -/
def RectangleComparison (c : P R → R) : Prop :=
  ∀ ν, unit ν → ∃ w : R, ∀ L : R, 0 < L → ∃ p a : R, L ≤ p ∧
    2*p + 2 ≤ 6*a ∧ a ≤ p*(c ν + c (opp ν)) + w

theorem tensionPositive {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) (h : RectangleComparison c)
    {ν : P R} (hu : unit ν) : 1 ≤ 6*c ν := by
  obtain ⟨w,hw⟩ := h ν hu
  apply Classical.byContradiction
  intro hn
  have hd : 0 < 1-6*c ν := by grind
  obtain ⟨L,hL,hL'⟩ : ∃ L : R, 0 < L ∧ 3*w < L*(1-6*c ν) := by
    by_cases ht : 0 < w
    · refine ⟨(3*w+1)/(1-6*c ν),positiveRatio (by grind) hd,?_⟩
      have := divCancel (3*w+1) _ hd
      grind
    · exact ⟨1,by grind,by grind⟩
  obtain ⟨p,a,hp,ha,ha'⟩ := hw L hL
  rw [(tensionSymmetry hr hb hc hu).2] at ha'
  have ht := OrderedRing.mul_le_mul_of_nonneg_right hp (Preorder.le_of_lt hd)
  grind

theorem interiorFromRectangles {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {c : P R → R} (hc : CellLaw B root c) (h : RectangleComparison c) :
    InteriorBound c := by
  refine ⟨1/12,by grind,?_⟩
  intro ν hu
  have := tensionPositive hr hb hc h hu
  grind

end
end PlanarLJ.Analysis
