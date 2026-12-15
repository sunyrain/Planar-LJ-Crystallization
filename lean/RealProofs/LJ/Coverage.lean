import LJ.InnerBody

/-! One half of Hausdorff convergence. Strong convergence of the orientation
field alone forces every point of the limiting crystal to be uniformly
approximated by atoms. No weak convergence of the empirical measure and
no stationarity, energy estimate or separation are needed for this step. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem smallTriangle {a b c z : P R} (ht : leftOf a b c) (hab : bond a b)
    (hca : bond c a) (hz : OpenTri a b c z) : d2 a z < 2 := by
  have nn (x y : P R) : 0 ≤ d2 x y := by
    have := OrderedRing.sq_nonneg (a := x.1-y.1)
    have := OrderedRing.sq_nonneg (a := x.2-y.2)
    unfold d2 norm2 dot csub
    simp only
    grind
  have zz (x : P R) : d2 x x = 0 := by unfold d2 norm2 dot csub; simp only; grind
  have h0 := hab.2
  have h1 := hca.2
  rw [distSymm c a] at h1
  have h := insidePositive ht hz (circlesPlane z a (-2) 0)
    (by rw [zz]; have := nn z a; grind) (by have := nn z b; grind) (by have := nn z c; grind)
  rw [zz] at h
  grind

theorem undoDistance {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    (a p z : P R) : natR n * d2 (relocate root n p a) z = d2 a (unscale root n p z) := by
  let t := root (natR n)
  have ht : 0 < t := rootPos hr (natPos hn)
  have hh : t*t = natR n := (hr.2.2.1 _ (natNonneg n)).2
  have h := divCancel 1 _ ht
  have h1 : t*((relocate root n p a).1-z.1) = a.1-(unscale root n p z).1 := by
    change t*(1/t*a.1-p.1-z.1) = a.1-t*(z.1+p.1)
    have := congrArg (fun u => u*a.1) h
    grind
  have h2 : t*((relocate root n p a).2-z.2) = a.2-(unscale root n p z).2 := by
    change t*(1/t*a.2-p.2-z.2) = a.2-t*(z.2+p.2)
    have := congrArg (fun u => u*a.2) h
    grind
  unfold d2 norm2 dot csub
  simp only
  rw [← h1,← h2,← hh]
  grind

theorem labeledSite {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {X : Config R} {p z : P R} (hh : label root n p X z ≠ origin) :
    ∃ a ∈ X, natR n * d2 (relocate root n p a) z < 2 := by
  have h : ∃ u, labelWitness root n p X z u := by
    apply Classical.byContradiction
    intro hn'
    apply hh
    rw [label,dif_neg hn']
  obtain ⟨u,a,ha,b,_,c,_,_,_,ht,h1,_,h3,ha',hb',hc',_⟩ := h
  refine ⟨a,ha,?_⟩
  rw [undoDistance hr hn]
  exact smallTriangle ht h1 h3 ⟨pullLeft hr hn ha',pullLeft hr hn hb',pullLeft hr hn hc'⟩

theorem holeLabel {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {X : Config R} {p z y : P R} {d : R} (hd : 8 < natR n*(d*d))
    (h : ¬∃ a ∈ X.map (relocate root n p), d2 a y < d*d) (hz : 4*d2 z y ≤ d*d) :
    label root n p X z = origin := by
  apply Classical.byContradiction
  intro hh
  obtain ⟨a,ha,h1⟩ := labeledSite hr hn hh
  apply h
  let b := relocate root n p a
  refine ⟨b,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
  change natR n*d2 b z < 2 at h1
  have h2 := distTwo b z y
  have h3 : 4*d2 b z < d*d := by
    apply Classical.byContradiction
    intro h4
    have hh' := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : d*d ≤ 4*d2 b z) (natNonneg n)
    grind
  grind

theorem noHoles {root : R → R} (hr : RealField R root) {K : P R → Prop}
    (hc : RoundCore K) {u : P R} (hu : unit u) {X : Nat → Config R} {p : Nat → P R}
    {h : Nat → Nat} (hi : Increasing h) {err : Nat → R} (hl : limit err 0)
    (he : ∀ j, limit (quad (fun z => root (d2 (label root (h j) (p j) (X (h j)) z)
      (if K z then u else origin)))) (err j))
    (d : R) (hd : 0 < d) :
    Eventually (fun j => ∀ y, K y →
      ∃ a ∈ (X (h j)).map (relocate root (h j) (p j)), d2 a y < d*d) := by
  obtain ⟨s,hs,hq⟩ := uniformSquares hr hc hd
  obtain ⟨M,hM⟩ := hl _ (OrderedRing.mul_pos hs hs)
  obtain ⟨N,hN,hN'⟩ := largeNat hr (OrderedRing.mul_pos hd hd) 8
  have hroot : root 1 = 1 := by
    obtain ⟨h0,h1⟩ := hr.2.2.1 1 (by grind)
    have h4 : (root 1-1)*(root 1+1) = 0 := by grind
    apply cancelEq (by grind : 0 < root 1+1)
    grind
  refine ⟨max M N,?_⟩
  intro j hj y hy
  have hj' := grows hi j
  have hn : 0 < h j := by omega
  have hlow := hN' (h j) (by omega)
  have hupp := close_upper (hM j (by omega))
  obtain ⟨v,hv⟩ := hq y hy
  apply Classical.byContradiction
  intro hole
  have cost : s*s ≤ err j := by
    apply squareCost hr hs (v := v) (he j)
    · intro x
      have hh (a b : P R) : 0 ≤ d2 a b := by
        have := OrderedRing.sq_nonneg (a := a.1-b.1)
        have := OrderedRing.sq_nonneg (a := a.2-b.2)
        unfold d2 norm2 dot csub
        simp only
        grind
      exact (hr.2.2.1 _ (hh _ _)).1
    · intro z hz
      obtain ⟨h1,h2⟩ := hv z hz
      have h0 := holeLabel hr hn hlow hole h2
      rw [h0,if_pos h1,distSymm,distZero,show norm2 u = 1 from hu,hroot]
      exact le_refl _
  grind

theorem innerHausdorff {root : R → R} (hr : RealField R root)
    {B : Bulk R} {S : Surface R} (hb : B.correct) (hs : S.correct B root)
    (hc : InteriorBound S.c) {u : P R} (hu : unit u) {X : Nat → Config R} {p : Nat → P R}
    {h : Nat → Nat} (hi : Increasing h) (hj : jointAlong B root S X h p u)
    (d : R) (hd : 0 < d) :
    Eventually (fun j => ∀ y, crystal B root S.c S.A u y →
      ∃ a ∈ (X (h j)).map (relocate root (h j) (p j)), d2 a y < d*d) := by
  obtain ⟨err,hl,he⟩ := hj.2
  have hv : unit (rot (rot u u) (rot (rot u u) (rot u u))) := by
    unfold unit at *
    simp only [normRot,hu]
    grind
  exact noHoles hr (coreBody hr hb hs hc hu) hv hi hl he d hd

end
end PlanarLJ.Analysis
