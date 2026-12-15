import LJ.Area

/-! Scalar compactness at surface scale. The existence of even one
finite subsequential limit of the rescaled excess is equivalent to
the sharp inequality for every finite configuration. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def natTail : Compact.Approach Nat where
  ev := Eventually
  top := ⟨0,fun _ _ => trivial⟩
  inhabit := by
    rintro p ⟨n,h⟩
    exact ⟨n,h n (Nat.le_refl _)⟩
  mono := by
    rintro p q ⟨n,h⟩ h'
    exact ⟨n,fun i hi => h' i (h i hi)⟩
  joint := by
    rintro p q ⟨n,h⟩ ⟨m,h'⟩
    exact ⟨max n m,fun i hi => ⟨h i (by omega),h' i (by omega)⟩⟩

theorem grows {f : Nat → Nat} (h : Increasing f) (n : Nat) : n ≤ f n := by
  induction n with
  | zero => omega
  | succ n ih => have := h n; omega

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem along {u : Nat → R} {a : R} (h : limit u a) {g : Nat → Nat}
    (hg : Increasing g) : limit (fun i => u (g i)) a := by
  intro e he
  obtain ⟨n,hn⟩ := h e he
  exact ⟨n,fun i hi => hn (g i) (Nat.le_trans hi (grows hg i))⟩

theorem chooseLater (p : Nat → Nat → Prop) (hp : ∀ n L : Nat, ∃ k : Nat, L < k ∧ p n k) :
    ∃ g, Increasing g ∧ ∀ n, p n (g n) := by
  let f := fun n L => Classical.choose (hp n L)
  have hf : ∀ n L, L < f n L ∧ p n (f n L) := fun n L => Classical.choose_spec (hp n L)
  let g := Nat.rec (motive := fun _ => Nat) (f 0 0) (fun n s => f (n+1) s)
  refine ⟨g,fun i => (hf (i+1) (g i)).1,?_⟩
  intro i
  cases i with
  | zero => exact (hf 0 0).2
  | succ i => exact (hf (i+1) (g i)).2

theorem boundedSubsequence {root : R → R} (hr : RealField R root)
    {u : Nat → R} {a b : R} (hb : Eventually (fun i => a ≤ u i ∧ u i ≤ b)) :
    ∃ g z, Increasing g ∧ limit (fun j => u (g j)) z ∧ a ≤ z ∧ z ≤ b := by
  obtain ⟨G,hG,z,hz⟩ := Compact.cluster (F := natTail) (f := u) hr hb
  have hb' := hG _ (show natTail.ev (fun i => a ≤ u i ∧ u i ≤ b) from hb)
  have hlo := Compact.lower hz (G.mono hb' (fun _ h => h.1))
  have hhi := Compact.upper hz (G.mono hb' (fun _ h => h.2))
  let p := fun j k => close (u k) z (1/natR (j+1))
  have hp : ∀ j L, ∃ k, L < k ∧ p j k := by
    intro j L
    have ht : natTail.ev (fun k => L < k) := ⟨L+1,fun k hk => hk⟩
    have hd := invPositive (natPos (R := R) (Nat.succ_pos j))
    obtain ⟨k,hk,hh⟩ := G.inhabit (G.joint (hG _ ht) (hz _ hd))
    exact ⟨k,hk,by unfold p close modR; split <;> grind⟩
  obtain ⟨g,hg,hp'⟩ := chooseLater p hp
  refine ⟨g,z,hg,?_,hlo,hhi⟩
  intro d hd
  obtain ⟨N,_,hN⟩ := largeNat hr hd 1
  refine ⟨N,?_⟩
  intro j hj
  have h1 := hN (j+1) (by omega)
  have hp1 := natPos (R := R) (Nat.succ_pos j)
  have h2 := divCancel 1 _ hp1
  have h3 : 1/(natR (j+1):R) ≤ d := by apply posCancel hp1; grind
  have h4 := hp' j
  unfold p close at h4
  unfold close
  grind

def scaled (B : Bulk R) (root : R → R) (F : Nat → R) (n : Nat) : R :=
  (F n - natR n*eStar B) / root (natR n)

theorem scaledBound {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    {n : Nat} (hn : 0 < n) : 0 ≤ scaled B root F n ∧ scaled B root F n ≤ upperC B := by
  have hp := rootPos hr (natPos (R := R) hn)
  have h1 := (finiteSharpIff hm).mp hbulk n
  have h2 := surfaceUpper hr hb hm n
  unfold scaled
  constructor <;> apply posCancel hp <;> rw [divCancel _ _ hp] <;> grind

theorem energyExtraction {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    {f : Nat → Nat} (hf : Increasing f) :
    ∃ g z, Increasing g ∧ limit (fun j => scaled B root F (f (g j))) z ∧
      0 ≤ z ∧ z ≤ upperC B := by
  apply boundedSubsequence hr (u := fun i => scaled B root F (f i))
  refine ⟨1,?_⟩
  intro n hn
  exact scaledBound hr hb hm hbulk (Nat.le_trans hn (grows hf n))

theorem energyLimitIff {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) :
    sharpBulk B ↔ ∃ f z, Increasing f ∧ limit (fun j => scaled B root F (f j)) z := by
  constructor
  · intro hbulk
    obtain ⟨g,z,hg,hz,_⟩ := energyExtraction hr hb hm hbulk (f := id) (fun n => Nat.lt_succ_self n)
    exact ⟨g,z,hg,hz⟩
  · rintro ⟨f,z,hf,hz⟩
    apply (surfaceTestIff hr hb hm).mpr
    obtain ⟨M,hM⟩ := hz 1 (by grind)
    refine ⟨1-z,?_⟩
    intro N
    let i := M+N+1
    have hg := grows hf i
    have h1 := close_lower (hM i (by unfold i; omega))
    have hp := rootPos hr (natPos (R := R) (by unfold i at *; omega : 0 < f i))
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : z-1 ≤ scaled B root F (f i)) (Preorder.le_of_lt hp)
    unfold scaled at h2
    rw [divCancel _ _ hp] at h2
    exact ⟨f i,by unfold i at *; omega,by grind⟩

end
end PlanarLJ.Analysis
