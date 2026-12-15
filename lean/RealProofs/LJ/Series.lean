import LJ.SecondVariation
import LJ.DilationLimit
/-!
Reindexing lattice series by the generator of the sixfold group. The
coefficient square itself need not have this symmetry.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def boxSum (b : R) (f : P R → R) (k : Nat) := vsum (latticeBox b k) f
def dominatesZ (b : R) (f : P R → R) (c : R) : Prop :=
  0 ≤ c ∧ ∀ x, Lattice b x → 0 ≤ f x ∧ f x ≤ c*zterm 3 x

theorem latticeSumExists {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {f : P R → R} {c : R} (h : dominatesZ B.b f c) :
    ∃ v, limit (boxSum B.b f) v := by
  have hlow : ∀ k, -c*B.z6 ≤ -boxSum B.b f k := by
    intro k
    have ht := sumCompare (latticeBox B.b k) f (fun p => c*zterm 3 p)
      (fun p hp => (h.2 _ (boxLattice _ _ p hp)).2)
    rw [sum_mul] at ht
    have hz := OrderedRing.mul_le_mul_of_nonneg_left
      (Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 k).1 h.1
    change boxSum B.b f k ≤ c*Zsum B.b 3 k at ht
    grind
  have hmono : ∀ k, 0 ≤ k → -boxSum B.b f (k+1) ≤ -boxSum B.b f k := by
    intro k _
    have ht := sumCompare (shell B.b k) (fun _ => 0) f
      (fun p hp => (h.2 _ (shellLattice _ _ hp)).1)
    rw [sum_zero] at ht
    rw [boxSum,latticeBox,appendSum,boxSum]
    grind
  obtain ⟨v,hv⟩ := decreasingLimit hr (fun k => -boxSum B.b f k) _ hlow 0 hmono
  refine ⟨-v,?_⟩
  intro d hd
  obtain ⟨N,hN⟩ := hv d hd
  refine ⟨N,?_⟩
  intro n hn
  have := close_upper (hN n hn)
  have := close_lower (hN n hn)
  unfold close modR
  split <;> grind

theorem positiveSubset {I : Type} (X Y : List I) (f : I → R)
    (hy : Y.Nodup) (hs : ∀ y ∈ Y, y ∈ X) (hf : ∀ x ∈ X, 0 ≤ f x) :
    vsum Y f ≤ vsum X f := by
  have h := nonposSubset X Y (fun x => (-1)*f x) hy hs
    (fun x hx => by have := hf x hx; grind)
  rw [sum_mul,sum_mul] at h
  grind

theorem spunZ {b : R} (hb : 4*b*b=3) (x : P R) : zterm 3 (spin b x) = zterm 3 x := by
  have ho : spin b origin = origin := by apply Prod.ext <;> simp only [spin,origin] <;> grind
  have he : spin b x = origin ↔ x = origin := by
    have hh := spinInj (x := x) (y := origin) hb
    rwa [ho] at hh
  have hn : norm2 (spin b x) = norm2 x := spinDot hb x x
  simp only [zterm,he,hn]

theorem rotateDomination {b : R} (hb : 4*b*b=3) {f : P R → R} {c : R}
    (h : dominatesZ b f c) : dominatesZ b (fun x => f (spin b x)) c := by
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := spinLattice hb (latticeToBox hx)
  have h' := h.2 _ (boxLattice _ _ _ hi)
  rwa [spunZ hb] at h'

theorem spunSumLimit {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {f : P R → R} {c u : R}
    (h : dominatesZ B.b f c) (hu : limit (boxSum B.b f) u) :
    limit (boxSum B.b (fun p => f (spin B.b p))) u := by
  let g := fun p => f (spin B.b p)
  obtain ⟨v,hv⟩ := latticeSumExists hr hb (rotateDomination hb.2.1 h)
  have h1 : v ≤ u := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := hv _ (Compact.halfPos (by grind : 0 < v-u))
    obtain ⟨j,hj⟩ := hu _ (Compact.halfPos (by grind : 0 < v-u))
    obtain ⟨m,hm⟩ := spunWithin hb.2.1 i
    have hc := positiveSubset (latticeBox B.b (j+m)) _ f
      (spinNodup hb.2.1 (latticeNodup hb.1 i)) (hm _ (by omega))
      (fun p hp => (h.2 _ (boxLattice _ _ p hp)).1)
    rw [sumMap] at hc
    have hs := close_lower (hi i (Nat.le_refl _))
    have ht := close_upper (hj (j+m) (by omega))
    have := twiceHalf (v-u)
    unfold boxSum at *
    grind
  have h2 : u ≤ v := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := hu _ (Compact.halfPos (by grind : 0 < u-v))
    obtain ⟨j,hj⟩ := hv _ (Compact.halfPos (by grind : 0 < u-v))
    let S := fun y => spin B.b (spin B.b (opp y))
    have inv : ∀ y, spin B.b (S y) = y := by
      intro y
      rw [show S y = spin B.b (spin B.b (opp y)) from rfl,spinThree hb.2.1]
      apply Prod.ext <;> simp only [opp] <;> grind
    obtain ⟨m,hm⟩ := finiteCutoff (b := B.b) ((latticeBox B.b i).map S) (by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      apply (spinLatticeIff hb.2.1 _).mp
      rw [inv]
      exact ⟨i,hy⟩)
    have sub : ∀ y ∈ latticeBox B.b i, y ∈ (latticeBox B.b (j+m)).map (spin B.b) := by
      intro y hy
      exact List.mem_map.mpr ⟨S y,hm _ (by omega) _ (List.mem_map_of_mem hy),inv y⟩
    have hc := positiveSubset _ _ f (latticeNodup hb.1 i) sub (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact ((rotateDomination hb.2.1 h).2 _ (boxLattice _ _ _ hx)).1)
    rw [sumMap] at hc
    have hs := close_lower (hi i (Nat.le_refl _))
    have ht := close_upper (hj (j+m) (by omega))
    have := twiceHalf (u-v)
    unfold boxSum at *
    grind
  rw [show u=v by grind]
  exact hv

end
end PlanarLJ.Analysis
