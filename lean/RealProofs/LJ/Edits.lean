import LJ.Perturb

/-! Finite replacement for the compactification argument in Lemma 3.
Each operation is recorded with an exact energy gain, a displacement
bound and, for moves, a lower bound on every new pair distance. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def delta (B : Bulk R) (X : Config R) := energy B X - natR X.length * eStar B

def LocalEdit (X Z : Config R) : Prop := ∃ x Y, X.Perm (x::Y) ∧
  (Z = Y ∨ ∃ p, Z = p::Y ∧ d2 x p ≤ 1 ∧ ∀ z ∈ Y, 1 ≤ 4*d2 p z)

def Improves (B : Bulk R) (X Z : Config R) : Prop :=
  LocalEdit X Z ∧ Z.Nodup ∧ 1 ≤ 1000000000000 * (delta B X - delta B Z)

inductive Edits (B : Bulk R) : Config R → Config R → Nat → Prop where
  | done (X) : Edits B X X 0
  | next {X Y Z n} (step : Improves B X Y) (tail : Edits B Y Z n) : Edits B X Z (n+1)

theorem moveBudget {t f d : R} (ht : 10000000000*t = 1) (hf : 4*f < -1)
    (hd : d ≤ t*f + 126900000*t*t) : 1 ≤ 1000000000000 * (-d) := by
  have := congrArg (fun z => z*t) ht
  have := congrArg (fun z => z*f) ht
  grind

theorem improveOnce {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    (hpack : PackingB R) {X : Config R} (hn : X.Nodup) (hh : ¬Loose X) :
    ∃ Z, Improves B X Z := by
  obtain ⟨s,hs,hS,x,hxx,y,hyy,hne,he,hc⟩ := shortWitness hr hn hh
  obtain ⟨Y,hp⟩ := permSite hxx
  have hl : X.length = Y.length+1 := hp.length_eq
  have hY := List.nodup_cons.mp (hp.nodup hn)
  by_cases hdel : 1 < 100*(vsum X (pair B x)-eStar B)
  · refine ⟨Y,⟨x,Y,hp,Or.inl rfl⟩,hY.2,?_⟩
    have := deleteSite B hp
    unfold delta
    rw [hl,embedSucc]
    grind
  have hf := (deletionOrForce hpack hb hs hS hxx hyy hne he hc).resolve_left hdel
  have hb' := energyCeiling hb
  have ha := nearExclusion hb hs hS hyy hne he (by grind)
  have hS' : Sep s (x::Y) := ⟨hp.nodup hn,fun a ha b hb =>
    hS.2 _ (hp.mem_iff.mpr ha) _ (hp.mem_iff.mpr hb)⟩
  let t : R := 1/10000000000
  have ht : 10000000000*t = 1 := divCancel 1 _ (by grind)
  let p := moved x (csub y x) t
  obtain ⟨hsep,he'⟩ := rowRemainder hb hs hS' hne he (by grind) ha.1
    (by grind : 0 < t) (by grind)
  have hp' : p ∉ Y := by
    intro h
    have h1 : 1 ≤ 4*d2 p p := hsep _ h
    unfold d2 norm2 csub dot at h1
    simp only at h1
    grind
  have hdist : d2 x p ≤ 1 := by
    have h1 : d2 x p = t*t*d2 x y := by
      unfold p moved d2 norm2 dot scale csub
      simp only
      grind
    have h2 := squareMono (by grind : 0 ≤ t) (by grind : t ≤ 1)
    have h3 := OrderedRing.mul_le_mul_of_nonneg_right h2 (Preorder.le_of_lt (squarePos x y hne))
    grind
  refine ⟨p::Y,⟨x,Y,hp,Or.inr ⟨p,rfl,hdist,hsep⟩⟩,List.nodup_cons.mpr ⟨hp',hY.2⟩,?_⟩
  have hzero : forceTerm B x (csub y x) x = 0 := by
    simp only [forceTerm,coeff]
    grind
  rw [vsumPerm hp] at hf
  change 4*(forceTerm B x (csub y x) x+vsum Y (forceTerm B x (csub y x))) < -1 at hf
  have h4 : 4*vsum Y (forceTerm B x (csub y x)) < -1 := by grind
  have h5 : 1 ≤ 1000000000000 * (-(energy B (p::Y)-energy B (x::Y))) := moveBudget ht h4 he'
  unfold delta
  rw [energyPerm B hp,hl,List.length_cons]
  grind

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem permLen {x : P R} {X Y : Config R} (h : X.Perm (x::Y)) :
    X.length = Y.length+1 := h.length_eq

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem editLength {X Z : Config R} (h : LocalEdit X Z) :
    Z.length ≤ X.length ∧ X.length ≤ Z.length+1 := by
  obtain ⟨x,Y,hp,h⟩ := h
  have hl := permLen hp
  rcases h with rfl|⟨p,rfl,_⟩
  · omega
  · rw [List.length_cons]
    omega

theorem editsBound {B : Bulk R} {X Z : Config R} {n : Nat} (h : Edits B X Z n) :
    Z.length ≤ X.length ∧ X.length ≤ Z.length+n ∧
    natR n ≤ 1000000000000*(delta B X-delta B Z) := by
  induction h with
  | done X =>
    have hz : (natR 0:R) = 0 := rfl
    rw [hz]
    exact ⟨by omega,by omega,by grind⟩
  | @next X Y Z n hi htail ih =>
    have h1 := editLength hi.1
    have h2 := hi.2.2
    rw [embedSucc]
    exact ⟨by omega,by omega,by grind⟩

theorem improvementAux {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    (hpack : PackingB R) (fuel : Nat) (X : Config R) (hn : X.Nodup)
    (hbound : 1000000000000*(delta B X+45*natR X.length) ≤ natR fuel) :
    ∃ Z n, Edits B X Z n ∧ Z.Nodup ∧ Loose Z := by
  induction fuel generalizing X with
  | zero =>
    by_cases hh : Loose X
    · exact ⟨X,0,.done X,hn,hh⟩
    obtain ⟨Z,hz⟩ := improveOnce hr hb hpack hn hh
    have h1 := stability hr hb Z hz.2.1
    have h2 := natOrder (R := R) (editLength hz.1).1
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt (negativeBulk hb))
      (natNonneg Z.length)
    have h4 := hz.2.2
    rw [show (natR 0:R) = 0 from rfl] at hbound
    unfold delta at h4 hbound
    grind
  | succ k ih =>
    by_cases hh : Loose X
    · exact ⟨X,0,.done X,hn,hh⟩
    obtain ⟨Y,hy⟩ := improveOnce hr hb hpack hn hh
    have h1 := natOrder (R := R) (editLength hy.1).1
    have h2 := hy.2.2
    rw [embedSucc] at hbound
    obtain ⟨Z,n,ht,hz,hs⟩ := ih Y hy.2.1 (by grind)
    exact ⟨Z,n+1,.next hy ht,hz,hs⟩

theorem finiteImprovement {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hpack : PackingB R) (X : Config R) (hn : X.Nodup) :
    ∃ Z n, Edits B X Z n ∧ Z.Nodup ∧ Loose Z := by
  obtain ⟨k,hk⟩ := hr.2.1 (1000000000000*(delta B X+45*natR X.length))
  exact improvementAux hr hb hpack k X hn (Preorder.le_of_lt hk)

theorem editBudget {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {F : Nat → R} (hm : ∀ n, minimum B n (F n)) {N : Nat} {X Z : Config R}
    (hx : admissible N X) (he : energy B X = F N) (hz : Z.Nodup)
    {n : Nat} (h : Edits B X Z n) :
    natR n ≤ (1000000000000*upperC B)^2 := by
  obtain ⟨h1,h2,h3⟩ := editsBound h
  let k := N-Z.length
  have h4 := hx.2
  have h5 : Z.length+k = N := by unfold k; omega
  have h6 : k ≤ n := by unfold k; omega
  have h7 := additionExcess hr hb hm Z.length k
  rw [h5] at h7
  have h8 := (hm Z.length).2 _ ⟨hz,rfl⟩
  unfold delta at h3
  rw [he,h4] at h3
  have h9 : natR n ≤ 1000000000000*upperC B*root (natR k) := by grind
  have h10 := squareMono (natNonneg (R := R) n) h9
  have h11 := (hr.2.2.1 _ (natNonneg k)).2
  have h12 := congrArg (fun t => (1000000000000*upperC B)^2*t) h11
  have h13 := OrderedRing.mul_le_mul_of_nonneg_left (natOrder h6)
    (OrderedRing.sq_nonneg (a := 1000000000000*upperC B))
  by_cases h0 : n = 0
  · rw [h0,show (natR 0:R) = 0 from rfl]
    exact OrderedRing.sq_nonneg
  apply posCancel (natPos (R := R) (by omega : 0 < n))
  grind

theorem groundEdits {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hpack : PackingB R) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {N : Nat} {X : Config R} (hx : admissible N X) (he : energy B X = F N) :
    ∃ Z n, Edits B X Z n ∧ Z.Nodup ∧ Loose Z ∧ natR n ≤ (1000000000000*upperC B)^2 := by
  obtain ⟨Z,n,h,hz,hs⟩ := finiteImprovement hr hb hpack X hx.1
  exact ⟨Z,n,h,hz,hs,editBudget hr hb hm hx he hz h⟩

end
end PlanarLJ.Analysis
