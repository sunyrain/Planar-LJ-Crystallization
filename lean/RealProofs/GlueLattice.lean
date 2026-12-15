import RectangleBridge
import SlopeMoment
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-! Lattice rounding in an arbitrary orthonormal frame. All copies use
integer translations and a possible half turn about a lattice midpoint. -/

theorem lattice_zsmul {b : ℝ} {x : Pt} (hx : Lattice b x) (j : ℤ) :
    Lattice b (j • x) := by
  obtain ⟨k,l,rfl⟩ := hx
  refine ⟨j*k,j*l,?_⟩
  ext <;> simp [latticePoint,intR_real] <;> ring

theorem near_integer (x : ℝ) : ∃ i : ℤ, x-1/2 ≤ i ∧ (i:ℝ) ≤ x+1/2 := by
  exact ⟨⌊x+1/2⌋, by linarith [Int.lt_floor_add_one (x+1/2)],Int.floor_le _⟩

theorem coord_fst (ν x : Pt) : (coord ν x).1 = cross ν x := by
  simp only [coord_apply,dot,perp,cross]
  ring

theorem lattice_near {B : Bulk ℝ} (hb : B.correct) {ν : Pt} (hu : unit ν)
    (n y : ℝ) : ∃ z : Pt, Lattice B.b z ∧
      n-2 ≤ dot z ν ∧ dot z ν ≤ n+2 ∧ y-2 ≤ cross ν z ∧ cross ν z ≤ y+2 := by
  let p := coord ν (y,n)
  obtain ⟨j,hj,hj'⟩ := near_integer (p.2/B.b)
  obtain ⟨i,hi,hi'⟩ := near_integer (p.1-j/2)
  let z := latticePoint B.b (intR i) (intR j)
  have hb' : B.b ≤ 1 := by nlinarith [hb.2.1]
  have h1 : -1/2 ≤ p.1-z.1 ∧ p.1-z.1 ≤ 1/2 := by
    simp only [z,latticePoint,intR_real]
    constructor <;> linarith
  have h2 : -1/2 ≤ p.2-z.2 ∧ p.2-z.2 ≤ 1/2 := by
    simp only [z,latticePoint,intR_real]
    have he := div_mul_cancel₀ p.2 hb.1.ne'
    constructor <;> linarith only [he,hb',mul_le_mul_of_nonneg_right hj hb.1.le,
      mul_le_mul_of_nonneg_right hj' hb.1.le]
  have h3 : d2 p z ≤ 2*2 := by
    simp only [d2,csub,norm2,dot]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2),
      mul_nonneg (sub_nonneg.mpr h2.1) (sub_nonneg.mpr h2.2)]
  have hn : dot p ν = n := congrArg Prod.snd (coord_sq hu (y,n))
  have ht : cross ν p = y := (coord_fst ν p).symm.trans
    (congrArg Prod.fst (coord_sq hu (y,n)))
  have h := projections (frame hu) (by norm_num : (0:ℝ) ≤ 2) h3
  refine ⟨z,⟨i,j,rfl⟩,?_⟩
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

structure Stride (B : Bulk ℝ) (ν : Pt) (l : ℝ) (a d : Pt) : Prop where
  la : Lattice B.b a
  ld : Lattice B.b d
  an : -2 ≤ dot a ν ∧ dot a ν ≤ 2
  ay : l-10 ≤ cross ν a ∧ cross ν a ≤ l-6
  dn : -l+6 ≤ dot d ν ∧ dot d ν ≤ -l+10
  dy : -2 ≤ cross ν d ∧ cross ν d ≤ 2

theorem choose_stride {B : Bulk ℝ} (hb : B.correct) {ν : Pt} (hu : unit ν) (l : ℝ) :
    ∃ a d, Stride B ν l a d := by
  obtain ⟨a,ha,h1,h2,h3,h4⟩ := lattice_near hb hu 0 (l-8)
  obtain ⟨d,hd,d1,d2,d3,d4⟩ := lattice_near hb hu (-l+8) 0
  exact ⟨a,d,⟨ha,hd,by constructor <;> linarith,by constructor <;> linarith,
    by constructor <;> linarith,by constructor <;> linarith⟩⟩

end PlanarLJ.RealCheck
