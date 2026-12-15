import LJ.Exterior

/-! A frozen half crystal is an admissible trial configuration in every
orientation. Compare each deep row with a translated lattice box. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def plusP (x z : P R) : P R := (x.1+z.1,x.2+z.2)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem axisMono {i j : Nat} (h : i ≤ j) {x : R} (hx : x ∈ axis i) :
    x ∈ axis j := by
  induction j with
  | zero => have he : i = 0 := by omega
            exact he ▸ hx
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ hx
    rw [axis]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (by omega)))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intAxis (z : Int) : ∃ k, (intR z:R) ∈ axis k := by
  have h0 : (natR 0:R) = 0 := rfl
  cases z with
  | ofNat n =>
    rw [intVia (z := Int.ofNat n) n 0 (show (n:Int) = (n:Int)-↑(0:Nat) by omega),h0,show (natR n:R)-0 = natR n by grind]
    cases n with
    | zero => exact ⟨0,by simp [axis,h0]⟩
    | succ n => exact ⟨n+1,by rw [axis]; exact List.mem_cons_self⟩
  | negSucc n =>
    rw [intVia 0 (n+1) (by omega),h0]
    have he : (0:R)-natR (n+1) = -natR (n+1) := by grind
    exact ⟨n+1,by rw [he,axis]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem latticeToBox {b : R} {x : P R} (h : Lattice b x) : latticeMember b x := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨k,hk⟩ := intAxis (R := R) i
  obtain ⟨m,hm⟩ := intAxis (R := R) j
  refine ⟨k+m,(enumerateBox b _).mem_iff.mp ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨_,axisMono (by omega : k ≤ k+m) hk,
    List.mem_map.mpr ⟨_,axisMono (by omega : m ≤ k+m) hm,rfl⟩⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem latticePlus {b : R} {x z : P R} (hx : Lattice b x) (hz : Lattice b z) :
    Lattice b (plusP x z) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,m,rfl⟩ := hz
  refine ⟨i+k,j+m,?_⟩
  rw [intAdd,intAdd]
  apply Prod.ext <;> simp only [latticePoint,plusP,Field.div_eq_mul_inv] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plusDist (x z : P R) : d2 x (plusP x z) = norm2 z := by
  unfold d2 norm2 dot csub plusP
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plusInj (x : P R) {y z : P R} (he : plusP x y = plusP x z) : y = z := by
  simp only [plusP,Prod.mk.injEq] at he
  apply Prod.ext <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plusNodup (x : P R) {Y : Config R} (h : Y.Nodup) :
    (Y.map (plusP x)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun hn he => hn (plusInj x he)) h

theorem boxRadius {b : R} (hb : 4*b*b = 3) {j : Nat} {z : P R}
    (hz : z ∈ latticeBox b j) : norm2 z ≤ (2*natR j)*(2*natR j) := by
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ((enumerateBox b j).mem_iff.mpr hz)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  have hu' := axisBound j u hu
  have hv' := axisBound j v hv
  have h1 := OrderedRing.mul_nonneg (by grind : 0 ≤ natR j-u) (by grind : 0 ≤ natR j+u)
  have h2 := OrderedRing.mul_nonneg (by grind : 0 ≤ natR j-v) (by grind : 0 ≤ natR j+v)
  have h3 := OrderedRing.sq_nonneg (a := u-v)
  have h4 := OrderedRing.sq_nonneg (a := (natR j:R))
  rw [triMetric hb]
  grind

theorem deepFull {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} (hl : 1 ≤ l) {j : Nat} {x z : P R} (hx : Lattice B.b x)
    (hd : Deep ν l 0 j x) (hz : z ∈ latticeBox B.b j) :
    inSquare ν l (plusP x z) ∧ referenceSite B ν (plusP x z) := by
  have ht := natNonneg (R := R) j
  have hp := projections (frame hu) (by grind : 0 ≤ 2*(natR j:R)) (x := x) (y := plusP x z)
    (by rw [plusDist]; exact boxRadius hb.2.1 hz)
  refine ⟨?_,latticeToBox (latticePlus hx (boxLattice _ _ _ hz)),?_⟩
  · unfold Deep at hd
    unfold inSquare inInterval
    grind
  · unfold Deep at hd
    grind

theorem nonposSubset {I : Type} (X Y : List I) (f : I → R) (hy : Y.Nodup)
    (hs : ∀ y ∈ Y, y ∈ X) (hf : ∀ x ∈ X, f x ≤ 0) :
    vsum X f ≤ vsum Y f := by
  induction Y generalizing X with
  | nil =>
    have h := sumCompare X f (fun _ => 0) hf
    rw [sum_zero] at h
    exact h
  | cons y Y ih =>
    obtain ⟨hn,hY⟩ := List.nodup_cons.mp hy
    obtain ⟨Z,hp⟩ : ∃ Z, X.Perm (y::Z) := by
      obtain ⟨U,V,h⟩ := List.mem_iff_append.mp (hs y List.mem_cons_self)
      rw [h]
      exact ⟨_,List.perm_middle⟩
    have hz : ∀ t ∈ Y, t ∈ Z := by
      intro t h
      have hh := hp.mem_iff.mp (hs t (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp hh with rfl|h'
      · exact False.elim (hn h)
      · exact h'
    have h := ih Z hY hz (fun t h => hf t (hp.mem_iff.mpr (List.mem_cons_of_mem _ h)))
    rw [vsumPerm hp]
    change f y + vsum Z f ≤ f y + vsum Y f
    grind

theorem translatedRow (B : Bulk R) (x : P R) (j : Nat) :
    vsum ((latticeBox B.b j).map (plusP x)) (pair B x) =
      (alpha B)^2*Zsum B.b 6 j - 2*alpha B*Zsum B.b 3 j := by
  rw [sumMap,Zsum,Zsum,← sum_mul,← sum_mul,← sumSub]
  apply vsumCongr
  intro z _
  by_cases he : z = origin
  · subst z
    have h : plusP x origin = x := by
      apply Prod.ext <;> simp only [plusP,origin] <;> grind
    simp only [h,pair,zterm]
    grind
  have hn : x ≠ plusP x z := by
    intro hh
    have h : plusP x origin = x := by
      apply Prod.ext <;> simp only [plusP,origin] <;> grind
    exact he (plusInj x (hh.symm.trans h.symm))
  rw [pair,if_neg hn,reciprocalSquare (squarePos x _ hn),plusDist,zterm,if_neg he,zterm,if_neg he]

theorem rowError {B : Bulk R} (hb : B.correct) (j : Nat) :
    (alpha B)^2*Zsum B.b 6 j - 2*alpha B*Zsum B.b 3 j - 2*eStar B ≤ 4*err j := by
  have h6 := Zinterval hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 j
  have h12 := Zinterval hb.2.1 (Or.inr rfl) hb.2.2.2.2.2 j
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left h12.1
    (OrderedRing.sq_nonneg (a := alpha B))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h6.2 (Preorder.le_of_lt (alphaPositive B hb))
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (alphaTwo hb)
    (Preorder.le_of_lt (errPos (R := R) j))
  have h4 := bulkValue B hb
  grind

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem referenceLattice {B : Bulk R} {ν x : P R} (h : referenceSite B ν x) :
    Lattice B.b x := by
  obtain ⟨⟨k,hk⟩,_⟩ := h
  exact boxLattice _ _ _ hk

theorem outsideAttract {B : Bulk R} (hb : B.correct) (ν : P R) (l : R)
    {x : P R} (h : Lattice B.b x) (k : Nat) : outsideSum B ν l x k ≤ 0 := by
  rw [← sum_zero (latticeBox B.b k)]
  apply sumCompare
  intro y hy
  split
  · exact latticeAttract hb h (boxLattice _ _ _ hy)
  · exact le_refl _

theorem frozenRow {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} (hl : 1 ≤ l) {X : Config R}
    (hf : ∀ y, y ∈ X ↔ inSquare ν l y ∧ referenceSite B ν y)
    {j : Nat} {x : P R} (hx : x ∈ X) (hd : Deep ν l 0 j x) :
    vsum X (pair B x) - 2*eStar B ≤ 4*err j := by
  have ht : ∀ z ∈ X, Lattice B.b z := fun z hz => referenceLattice ((hf z).mp hz).2
  have hc : ∀ y ∈ (latticeBox B.b j).map (plusP x), y ∈ X := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (hf _).mpr (deepFull hb hu hl (ht _ hx) hd hz)
  have h1 := nonposSubset X _ (pair B x) (plusNodup x (latticeNodup hb.1 j)) hc
    (fun z hz => latticeAttract hb (ht _ hx) (ht z hz))
  rw [translatedRow] at h1
  have h2 := rowError hb j
  grind

theorem frozenUpper {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} (hl : 1 ≤ l) {X : Config R}
    (hx : admissibleCell B root ν l X)
    (hf : ∀ y, y ∈ X ↔ inSquare ν l y ∧ referenceSite B ν y) (k : Nat) :
    cellPartial B ν l X k ≤ 442368*l := by
  have hdeep : ∀ x ∈ X, Deep ν l 0 0 x := by
    intro x h
    obtain ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,_,h5⟩ := (hf x).mp h
    unfold Deep
    rw [show (natR 0:R) = 0 from rfl]
    grind
  have hsum := boundarySum hr hu hl (by grind : 0 ≤ l)
    (fun x => vsum X (pair B x) - 2*eStar B) X (cellSep hx) hdeep
    (fun _ _ h hd => frozenRow hb hu hl hf h hd)
  rw [sumSub,sumConst] at hsum
  have hpos : vsum X (fun _ => (0:R)) ≤ vsum X (fun x => -outsideSum B ν l x k) := by
    apply sumCompare
    intro x h
    have := outsideAttract hb ν l (referenceLattice ((hf x).mp h).2) k
    grind
  rw [sum_zero] at hpos
  have h1 := cellAccounting B ν l X k
  have h2 := twiceHalf (vsum X fun x => vsum X (pair B x))
  unfold energy at h1
  grind

theorem linearUpper {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l v : R} (hl : 1 ≤ l) (hv : cellInf B root ν l v) :
    v ≤ 442368*l := by
  obtain ⟨X,hx,hf⟩ := frozenCell hr hb hu (by grind : 0 < l)
  obtain ⟨w,hw⟩ := hv.1 X hx
  apply le_trans (hv.2.1 w ⟨X,hx,hw⟩)
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hk⟩ := hw (w-442368*l) (by grind)
  have h := close_lower (hk k (Nat.le_refl _))
  have h1 := frozenUpper hr hb hu hl hx hf k
  grind

end
end PlanarLJ.Analysis
