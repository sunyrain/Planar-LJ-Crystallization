import LJ.Certificates

/-! A direct finite induction for the sharp lower bound. The two
remaining geometric inputs are PackingB and the separated case. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Loose (X : Config R) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 855^2 ≤ (1000:R)^2*d2 x y

def separatedBulk (B : Bulk R) : Prop :=
  ∀ X : Config R, X.Nodup → Loose X → natR X.length*eStar B ≤ energy B X

theorem contactFloor {B : Bulk R} (hb : B.correct) {x y : P R} (hn : x ≠ y)
    (hd : (1000:R)^2 * d2 x y ≤ 855^2) :
    packingParameter ≤ coeff B x y ∧ 2715 ≤ 1000*coeff B x y := by
  have hp := squarePos x y hn
  have ha := alphaSharp hb
  have he := coeffPoly B x y hn
  have h1 := cubeMono (by grind : 0 ≤ 1000^2*d2 x y) hd
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (coeffPos hb x y)
  have h3 : (100000*855^6:R)*packingParameter = 106091*1000^6 :=
    divCancel _ _ (by grind)
  grind

theorem contactInequality (hpack : PackingB R) {B : Bulk R} (hb : B.correct)
    {s : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    {x y : P R} (hxx : x ∈ X) (hyy : y ∈ X) (hne : x ≠ y) (he : d2 x y = s*s)
    (hd : (1000:R)^2 * (s*s) ≤ 855^2) :
    -167 + 3*vsum X (forceTerm B x (csub y x)) ≤ 50*vsum X (pair B x) := by
  obtain ⟨ha,ha'⟩ := contactFloor hb hne (by rw [he]; exact hd)
  obtain ⟨Y,hp'⟩ := permSite hyy
  have h2 : Sep s (y::Y) := by
    exact ⟨hp'.nodup hx.1,fun a h b h' =>
      hx.2 a (hp'.mem_iff.mpr h) b (hp'.mem_iff.mpr h')⟩
  have h3 := (List.mem_cons.mp (hp'.mem_iff.mp hxx)).resolve_left hne
  have h4 := hpack s x y Y hs h2 h3 he
  have h5 : vsum Y (packScore (coeff B x y) x y) ≤ vsum Y (packScore packingParameter x y) := by
    apply sumCompare
    intro z hz
    by_cases hh : x = z
    · simp only [packScore,if_pos hh]; exact le_refl _
    have hz' := h2.2 x (List.mem_cons_of_mem _ h3) z (List.mem_cons_of_mem _ hz) hh
    exact scoreDecreases (by grind) ha
  have h6 : 2*vsum X (packScore (coeff B x y) x y) ≤ 295-86*coeff B x y := by
    rw [vsumPerm hp']
    change 2*(packScore (coeff B x y) x y y + vsum Y (packScore (coeff B x y) x y)) ≤ _
    rw [fixedContact hne]
    grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left h6 (coeffPos hb x y)
  have h8 := sumScore B hne X
  have h9 := OrderedRing.mul_nonneg (by grind : 0 ≤ 1000*coeff B x y-2715)
    (by grind : 0 ≤ 86000*coeff B x y-61510)
  grind

theorem deletionOrForce (hpack : PackingB R) {B : Bulk R} (hb : B.correct)
    {s : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    {x y : P R} (hxx : x ∈ X) (hyy : y ∈ X) (hne : x ≠ y) (he : d2 x y = s*s)
    (hd : (1000:R)^2 * (s*s) ≤ 855^2) :
    1 < 100*(vsum X (pair B x)-eStar B) ∨ 4*vsum X (forceTerm B x (csub y x)) < -1 := by
  have := contactInequality hpack hb hs hx hxx hyy hne he hd
  have := energyCeiling hb
  grind

theorem shortWitness {root : R → R} (hr : RealField R root) {X : Config R}
    (hn : X.Nodup) (hh : ¬Loose X) :
    ∃ s : R, 0 < s ∧ Sep s X ∧ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ d2 x y = s*s ∧
      (1000:R)^2 * (s*s) ≤ 855^2 := by
  have h' : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (1000:R)^2*d2 x y < 855^2 := by
    apply Classical.byContradiction
    intro h
    apply hh
    intro x hx y hy hne
    have h1 : ¬ (1000:R)^2*d2 x y < 855^2 := fun h0 => h ⟨x,hx,y,hy,hne,h0⟩
    grind
  obtain ⟨x,hx,y,hy,hne,hd⟩ := h'
  obtain ⟨s,hs,hsep,a,ha,b,hb,hab,h⟩ := closest hr hn hx hy hne
  have := hsep.2 x hx y hy hne
  exact ⟨s,hs,hsep,a,ha,b,hb,hab,h,by grind⟩

theorem deleteSite (B : Bulk R) {X Y : Config R} {x : P R} (h : X.Perm (x::Y)) :
    energy B X = energy B Y + vsum X (pair B x) := by
  rw [energyPerm B h,vsumPerm h,addOne]
  change energy B Y + vsum Y (pair B x) = energy B Y + (pair B x x + vsum Y (pair B x))
  have h0 : pair B x x = 0 := by simp [pair]
  grind

theorem sharpOfSeparated {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hpack : PackingB R) (hsep : separatedBulk B) : sharpBulk B := by
  obtain ⟨F,hm⟩ := minimumSequence hr hb
  apply (finiteSharpIff hm).mpr
  intro n
  induction n with
  | zero =>
    rw [zeroEnergy (hm 0)]
    change (0:R)*eStar B ≤ 0
    grind
  | succ n ih =>
    obtain ⟨X,hx,he⟩ := (hm (n+1)).1
    by_cases hh : Loose X
    · have h := hsep X hx.1 hh
      rw [he,hx.2] at h
      exact h
    obtain ⟨s,hs,hS,x,hxx,y,hyy,hne,hd,hc⟩ := shortWitness hr hx.1 hh
    have hu := deletionOrForce hpack hb hs hS hxx hyy hne hd hc
    rw [forceBalance (hm _) hx he hxx] at hu
    obtain ⟨Y,hp⟩ := permSite hxx
    have hy : admissible n Y := by
      have h1 := hp.length_eq
      rw [List.length_cons] at h1
      have h2 := hx.2
      exact ⟨(List.nodup_cons.mp (hp.nodup hx.1)).2,by omega⟩
    have h1 := (hm _).2 _ hy
    have h2 := deleteSite B hp
    rw [embedSucc]
    grind

end
end PlanarLJ.Analysis
