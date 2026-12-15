import LJ.Support

/-! An exterior counting criterion for the other half of Hausdorff
convergence. It is enough to count sites with a missing quadrant
outside each fixed neighbourhood of the limiting crystal. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def VacuumSparse (root : R → R) (X : Nat → Config R) (h : Nat → Nat)
    (p : Nat → P R) (K : P R → Prop) : Prop :=
  ∀ r t : R, 0 < r → 0 < t → Eventually (fun j =>
    ∃ Y : Config R, natR Y.length ≤ t*root (natR (h j)) ∧
      ∀ x ∈ X (h j), exposed (X (h j)) x →
        ¬NearSet K (relocate root (h j) (p j) x) r → x ∈ Y)

theorem scaleProjection {root : R → R} {n : Nat} (hn : 0 < root (natR n)) (p v x : P R) :
    root (natR n)*(dot (relocate root n p x) v+dot p v) = dot x v := by
  have h := congrArg (fun a => a*dot x v) (divCancel 1 _ hn)
  unfold dot relocate csub scale at *
  simp only at *
  grind

theorem outsideForcesCount {B : Bulk R} (hb : B.correct) {n : Nat} {m : R}
    (hm : minimum B n m) {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {root : R → R} (hn : 0 < root (natR n)) {K : P R → Prop} {v : P R}
    (hv : unit v) {a r : R} (ha : ∀ y, K y → dot y v ≤ a) (hr : 0 < r)
    {p : P R} {x z : P R} (hx' : x ∈ X) (hz : z ∈ X)
    (h1 : dot (relocate root n p x) v ≤ a+r)
    (h2 : a+2*r < dot (relocate root n p z) v)
    {Y : Config R} (hy : ∀ b ∈ X, exposed X b → ¬NearSet K (relocate root n p b) r → b ∈ Y) :
    root (natR n)*r < 4*natR Y.length := by
  let t := root (natR n)*(a+r+dot p v)
  have h3 : dot x v ≤ t := by
    have := scaleProjection hn p v x
    have := OrderedRing.mul_le_mul_of_nonneg_left h1 (Preorder.le_of_lt hn)
    unfold t
    grind
  have h4 := projectedBound hb hm hx he hv hx' hz h3 (Y := Y) (by
    intro b hb' ht hbad
    apply hy b hb' hbad
    apply supportDistance hr hv ha
    have h' := scaleProjection hn p v b
    unfold t at ht
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : dot (relocate root n p b) v ≤ a+r)
      (Preorder.le_of_lt hn)
    grind)
  have hp := scaleProjection hn p v z
  have h5 := OrderedRing.mul_lt_mul_of_pos_left h2 hn
  unfold t at h4
  grind

theorem crystalZero {B : Bulk R} {root : R → R} {S : Surface R} {u : P R}
    (hi : InteriorBound S.c) : crystal B root S.c S.A u origin := by
  obtain ⟨t,ht,hc⟩ := hi
  have h0 : within t 0 := ⟨by grind,by grind⟩
  refine ⟨origin,innerBox ht hc h0 h0,?_⟩
  unfold origin scale rot
  apply Prod.ext <;> simp only <;> grind

theorem fullHausdorff {root : R → R} (hr : RealField R root)
    {B : Bulk R} {S : Surface R} (hb : B.correct) (hs : S.correct B root)
    (hc : InteriorBound S.c) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {u : P R} (hu : unit u) {X : Nat → Config R} (hx : GroundSequence B F X)
    {p : Nat → P R} {h : Nat → Nat} (hi : Increasing h)
    (hj : jointAlong B root S X h p u)
    (hv : VacuumSparse root X h p (crystal B root S.c S.A u))
    (d : R) (hd : 0 < d) :
    Eventually (fun j => closeSets ((X (h j)).map (relocate root (h j) (p j)))
      (crystal B root S.c S.A u) d) := by
  obtain ⟨r,hr',hsep⟩ := crystalBuffer hr hb hs hc hu hd
  obtain ⟨N,hN⟩ := innerHausdorff hr hb hs hc hu hi hj d hd
  obtain ⟨M,hM⟩ := innerHausdorff hr hb hs hc hu hi hj r hr'
  have hr4 : 0 < r/4 := by
    have := divCancel r (4:R) (by grind)
    grind
  obtain ⟨L,hL⟩ := hv r (r/4) hr' hr4
  refine ⟨N+M+L+1,?_⟩
  intro j hj'
  refine ⟨?_,hN j (by omega)⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  apply Classical.byContradiction
  intro hno
  obtain ⟨v,b,hv',hb',h2⟩ := hsep _ hno
  obtain ⟨w,hw,hclose⟩ := hM j (by omega) origin (crystalZero hc)
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hw
  have h0 := hb' origin (crystalZero hc)
  have h3 := (projections (frame hv') (Preorder.le_of_lt hr') (Preorder.le_of_lt hclose)).1
  obtain ⟨Y,hY,hcount⟩ := hL j (by omega)
  have hg := grows hi j
  have hn := rootPos hr (natPos (R := R) (by omega : 0 < h j))
  have h4 := outsideForcesCount hb (hm (h j)) (hx (h j)).1 (hx (h j)).2 hn hv' hb' hr'
    (p := p j) hx' hz (by grind) h2 hcount
  have h5 := congrArg (fun t => t*root (natR (h j))) (divCancel r (4:R) (by grind))
  grind

end
end PlanarLJ.Analysis
