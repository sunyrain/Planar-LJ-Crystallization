import GlueLattice
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

abbrev CopyId := ℤ × Bool

def stripIds (N : ℕ) : Finset CopyId :=
  Finset.Icc (-(N:ℤ)) (N:ℤ) ×ˢ Finset.univ

theorem mem_stripIds {N : ℕ} {i : CopyId} :
    i ∈ stripIds N ↔ -(N:ℤ) ≤ i.1 ∧ i.1 ≤ (N:ℤ) := by
  simp [stripIds]

theorem stripIds_card (N : ℕ) : (stripIds N).card = 2*(2*N+1) := by
  simp [stripIds,Int.card_Icc]
  omega

def central (N : ℕ) (i : CopyId) : Prop := -(N:ℤ) < i.1 ∧ i.1 < (N:ℤ)

def place (a d : Pt) (i : CopyId) (x : Pt) : Pt :=
  i.1 • a + (if i.2 then d-x else x)

theorem place_inj (a d : Pt) (i : CopyId) : Function.Injective (place a d i) := by
  intro x y
  cases i with
  | mk j b => cases b <;> simp [place]

theorem place_d2 (a d : Pt) (i : CopyId) (x y : Pt) :
    d2 (place a d i x) (place a d i y) = d2 x y := by
  obtain ⟨j,b⟩ := i
  cases b <;> simp [d2,norm2,csub,dot,place]
  ring

theorem place_pair (B : Bulk ℝ) (a d : Pt) (i : CopyId) (x y : Pt) :
    pair B (place a d i x) (place a d i y) = pair B x y := by
  simp only [pair,(place_inj a d i).eq_iff,place_d2]

theorem place_lattice {B : Bulk ℝ} {ν a d x : Pt} {l : ℝ} (h : Stride B ν l a d)
    (i : CopyId) (hx : Lattice B.b x) : Lattice B.b (place a d i x) := by
  apply latticePlus (lattice_zsmul h.la i.1)
  split
  · exact latticeDiff h.ld hx
  · exact hx

theorem place_n (ν a d x : Pt) (i : CopyId) :
    dot (place a d i x) ν = i.1 * dot a ν +
      (if i.2 then dot d ν-dot x ν else dot x ν) := by
  obtain ⟨j,b⟩ := i
  cases b <;> simp [place,dot] <;> ring

theorem place_y (ν a d x : Pt) (i : CopyId) :
    cross ν (place a d i x) = i.1 * cross ν a +
      (if i.2 then cross ν d-cross ν x else cross ν x) := by
  obtain ⟨j,b⟩ := i
  cases b <;> simp [place,cross] <;> ring

theorem relative_copy (a d : Pt) (i j : CopyId) (hij : i ≠ j) :
    ∃ k : CopyId, (k.1 ≠ 0 ∨ k.2 = true) ∧
      ∀ x, place a d j x = place a d i (place a d k x) := by
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  refine ⟨(if u then i-j else j-i, xor u v),?_,?_⟩
  · cases u <;> cases v <;> simp_all <;> omega
  intro x
  cases u <;> cases v <;> simp [place,sub_smul] <;> abel

theorem adjacent_copy (a d : Pt) {N : ℕ} {i : CopyId} (hi : central N i)
    (k : CopyId) (hk : -1 ≤ k.1 ∧ k.1 ≤ 1) :
    ∃ j ∈ stripIds N, ∀ x, place a d i (place a d k x) = place a d j x := by
  obtain ⟨i,u⟩ := i
  obtain ⟨k,v⟩ := k
  refine ⟨(if u then i-k else i+k, xor u v),mem_stripIds.mpr ?_,?_⟩
  · cases u <;> simp [central] at * <;> omega
  intro x
  cases u <;> cases v <;> simp [place,add_smul,sub_smul] <;> abel

def copies (a d : Pt) (X : Config ℝ) (N : ℕ) : Finset Pt :=
  (stripIds N).biUnion fun i => X.toFinset.image (place a d i)

theorem mem_copies {a d w : Pt} {X : Config ℝ} {N : ℕ} :
    w ∈ copies a d X N ↔ ∃ i ∈ stripIds N, ∃ x ∈ X, place a d i x = w := by
  simp [copies]

theorem copy_in {a d x : Pt} {X : Config ℝ} {N : ℕ} {i : CopyId} (hi : i ∈ stripIds N)
    (hx : x ∈ X) : place a d i x ∈ copies a d X N :=
  mem_copies.mpr ⟨i,hi,x,hx,rfl⟩

theorem neighbor_in {a d x : Pt} {X : Config ℝ} {N : ℕ} {i : CopyId} (hi : central N i)
    {k : CopyId} (hk : -1 ≤ k.1 ∧ k.1 ≤ 1) (hx : x ∈ X) :
    place a d i (place a d k x) ∈ copies a d X N := by
  obtain ⟨j,hj,he⟩ := adjacent_copy a d hi k hk
  rw [he]
  exact copy_in hj hx

end PlanarLJ.RealCheck
