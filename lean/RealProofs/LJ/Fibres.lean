import LJ.Radius
import LJ.UnitBinding
/-! Counting lattice bonds through a straight interface. Each fibre of
det(p,x) has at most det(p,z)/b admissible starting sites for ANY lattice
vector z transverse to p with positive determinant. In particular z may
join two consecutive occupied fibres. This does not require a rational
interface direction or a choice of primitive coordinates. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem spacedCount {I : Type} (X : List I) (f : I → R) {u v d : R}
    (hn : X.Nodup) (hu : u < v) (hd : 0 < d)
    (hx : ∀ x ∈ X, u ≤ f x ∧ f x < v)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f x ≤ f y → f x+d ≤ f y) :
    natR X.length*d < v-u+d := by
  suffices h : ∀ k : Nat, ∀ Y : List I, Y.length = k → Y.Nodup → (∀ x ∈ Y, x ∈ X) →
      ∀ a, a < v → (∀ x ∈ Y, a ≤ f x) → natR k*d < v-a+d from
    h _ X rfl hn (fun _ h => h) u hu (fun x h => (hx x h).1)
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hv _
    rw [show (natR 0:R) = 0 from rfl]; grind
  | succ k ih =>
    intro Y hl hy hsub a hav ha
    obtain ⟨y,hy'⟩ := nonemptySites (by omega : 0 < Y.length)
    obtain ⟨p,hp,hmin⟩ := minMember Y f hy'
    obtain ⟨A,C,hac⟩ := List.mem_iff_append.mp hp
    have perm : Y.Perm (p::(C++A)) := by rw [hac]; exact List.perm_append_comm
    have hn' := List.nodup_cons.mp (perm.nodup hy)
    have hlen : (C++A).length = k := by
      have := perm.length_eq; rw [List.length_cons] at this; omega
    have hmem : ∀ x ∈ C++A, x ∈ Y := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
    have low : ∀ x ∈ C++A, a+d ≤ f x := by
      intro x h
      have hc := hmem x h
      have hne : p ≠ x := by intro he; rw [he] at hn'; exact hn'.1 h
      have := hs p (hsub _ hp) x (hsub _ hc) hne (hmin _ hc)
      have := ha p hp
      grind
    rw [embedSucc]
    by_cases hpos : 0 < k
    · obtain ⟨x,hx'⟩ := nonemptySites (by omega : 0 < (C++A).length)
      have hv := (hx x (hsub x (hmem x hx'))).2
      have := low x hx'
      have := ih _ hlen hn'.2 (fun _ h => hsub _ (hmem _ h)) (a+d) (by grind) low
      grind
    · rw [show k = 0 by omega,show (natR 0:R) = 0 from rfl]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem detIntegral {b : R} {p x : P R} (hp : Lattice b p) (hx : Lattice b x) :
    ∃ i : Int, cross p x = b*intR i := by
  obtain ⟨a,c,rfl⟩ := hp
  obtain ⟨d,e,rfl⟩ := hx
  refine ⟨a*e-c*d,?_⟩
  rw [intSub,intMul,intMul]
  simp only [cross,latticePoint]
  grind

theorem integerJump {b : R} (hb : 0 < b) {i j : Int} (h : b*intR i < b*intR j) :
    b*intR i+b ≤ b*intR j := by
  have hlt : i < j := by
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (intSmallLe (R := R) (by omega : j ≤ i)) (Preorder.le_of_lt hb)
    grind
  have ht := OrderedRing.mul_le_mul_of_nonneg_left
    (intSmallLe (R := R) (by omega : i+1 ≤ j)) (Preorder.le_of_lt hb)
  rw [intAdd,show (intR 1:R) = 1 by change (0:R)+1-0=1; grind] at ht
  grind

theorem detJump {b : R} (hb : 0 < b) {p x : P R} (hp : Lattice b p) (hx : Lattice b x)
    (h : 0 < cross p x) : b ≤ cross p x := by
  obtain ⟨j,hj⟩ := detIntegral hp hx
  have he : b*intR 0 = 0 := by change b*(0-0)=0; grind
  have := integerJump hb (by grind : b*intR 0 < b*intR j)
  grind

theorem detGap {b : R} (hb : 0 < b) {p z v ν : P R}
    (hz : Lattice b z) (hv : Lattice b v) (hd : 0 < dot p ν)
    (hg : 0 < cross p z) (hc : cross p v = 0) (hn : v ≠ origin)
    (hu : 0 ≤ dot v ν) : b*dot p ν ≤ cross p z*dot v ν := by
  have h1 : 0 < dot v ν := by
    apply Classical.byContradiction; intro h
    have h2 : dot p ν*v.1 = dot v ν*p.1 - cross p v*ν.2 := by
      simp only [dot,cross]; grind
    have h3 : dot p ν*v.2 = dot v ν*p.2 + cross p v*ν.1 := by
      simp only [dot,cross]; grind
    have h4 : dot v ν = 0 := by grind
    rw [h4,hc] at h2 h3
    have h5 : dot p ν ≠ 0 := by grind
    apply hn; apply Prod.ext <;> simp only [origin] <;> grind
  have h2 : cross p z*dot v ν = cross v z*dot p ν + cross p v*dot z ν := by
    simp only [dot,cross]; grind
  rw [hc] at h2
  have h3 := OrderedRing.mul_pos hg h1
  have h4 : 0 < cross v z := by
    apply Classical.byContradiction; intro h
    have := OrderedRing.mul_nonneg (by grind : 0 ≤ -cross v z) (Preorder.le_of_lt hd)
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_right (detJump hb hv hz h4) (Preorder.le_of_lt hd)
  grind

def starts (b : R) (p ν x : P R) := Lattice b x ∧ -dot p ν ≤ dot x ν ∧ dot x ν < 0

theorem fibreCount {b : R} (hb : 0 < b) {p ν z : P R} (hp : Lattice b p)
    (hz : Lattice b z) (hd : 0 < dot p ν) (hg : 0 < cross p z)
    {X : Config R} (hn : X.Nodup) (hx : ∀ x ∈ X, starts b p ν x)
    {a : R} (ha : ∀ x ∈ X, cross p x = a) : b*natR X.length ≤ cross p z := by
  let g := cross p z
  let d := dot p ν
  have h0 := OrderedRing.mul_pos hg hd
  have h1 := OrderedRing.mul_pos hb hd
  have ht : ∀ x ∈ X, -(g*d) ≤ g*dot x ν ∧ g*dot x ν < 0 := by
    intro x h
    obtain ⟨_,hl,hh⟩ := hx x h
    have := OrderedRing.mul_le_mul_of_nonneg_left hl (Preorder.le_of_lt hg)
    have := OrderedRing.mul_pos hg (by grind : 0 < -dot x ν)
    unfold g d; grind
  have h2 := spacedCount X (fun x => g*dot x ν) hn (by unfold g d; grind : -(g*d) < 0) h1 ht (by
    intro x hxx y hyy he hu
    have hc : cross p (csub y x) = 0 := by
      have h := ha x hxx; have h' := ha y hyy
      simp only [cross,csub] at h h' ⊢; grind
    have hn' : csub y x ≠ origin := by
      intro h
      simp only [csub,origin,Prod.mk.injEq] at h
      apply he; apply Prod.ext <;> grind
    have he' : dot (csub y x) ν = dot y ν-dot x ν := by simp only [dot,csub]; grind
    have hd' : 0 ≤ dot (csub y x) ν := by
      apply posCancel hg
      rw [he']; unfold g at hu; grind
    have := detGap hb hz (latticeDiff (hx y hyy).1 (hx x hxx).1) hd hg hc hn' hd'
    rw [he'] at this
    unfold g; grind)
  obtain ⟨i,hi⟩ := detIntegral hp hz
  have he : (intR (X.length:Int):R) = natR X.length := by
    rw [intVia X.length 0 (by omega),show (natR 0:R) = 0 from rfl]; grind
  apply Classical.byContradiction; intro h
  have h3 := integerJump hb (by grind : b*intR i < b*intR (X.length:Int))
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3 (Preorder.le_of_lt hd)
  rw [← hi,he] at h4
  unfold g d at h2
  grind

end
end PlanarLJ.Analysis
