import LJ.Paper
import LJ.Allocation
/-!
A second route to page 3 that factors the geometric and upper estimates,
the coarea split and the cost of exterior defects. The unproved parts
are explicit arguments. No certificate is asserted to exist here.
-/
namespace PlanarLJ.Model
open Std Lean.Grind Classical PlanarLJ.Analysis PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def SplitWitness (A b P : R) : Prop :=
  ∃ b₁ b₂ P₁ P₂ : R, 0 < b₁ ∧ 0 < b₂ ∧ b₁+b₂ = b ∧ P₁+P₂ ≤ P ∧
    FrontApproximation A b₁ P₁ ∧ FrontApproximation A b₂ P₂

theorem splitStrict {root : R → R} (hr : RealField R root) {A b P : R} (ha : 0 < A)
    (h : SplitWitness A b P) : 2*root (A*b) < P := by
  obtain ⟨x,y,u,v,hx,hy,hxy,hs,h₁,h₂⟩ := h
  have h₃ := isoperimetryFromFront hr ha hx h₁
  have h₄ := isoperimetryFromFront hr ha hy h₂
  have hp := OrderedRing.mul_pos ha hx
  have hq := OrderedRing.mul_pos ha hy
  have ht := OrderedRing.mul_pos ha (show 0 < b by grind)
  have he₁ := (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  have he₂ := (hr.2.2.1 _ (Preorder.le_of_lt hq)).2
  obtain ⟨hs₀,he₃⟩ := hr.2.2.1 _ (Preorder.le_of_lt ht)
  have he₄ := congrArg (fun t => A*t) hxy
  have := Selection.strictSplit (rootPos hr hp) (rootPos hr hq) hs₀ (by grind)
  grind

def ExteriorControl (root : R → R) (X : Nat → Config R) (h : Nat → Nat)
    (p : Nat → P R) (K : P R → Prop) (v : R) : Prop :=
  ∀ r : R, 0 < r → ∃ C : R, 0 ≤ C ∧ ∀ d : R, 0 < d → Eventually (fun j =>
    ∃ Y : Config R, natR Y.length ≤ (C*v+d)*root (natR (h j)) ∧
      ∀ x ∈ X (h j), exposed (X (h j)) x →
        ¬NearSet K (relocate root (h j) (p j) x) r → x ∈ Y)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem zeroExteriorControl {root : R → R} {X : Nat → Config R} {h : Nat → Nat}
    {p : Nat → P R} {K : P R → Prop} {v : R} (he : ExteriorControl root X h p K v)
    (hz : v = 0) : VacuumSparse root X h p K := by
  intro r t hr ht
  obtain ⟨C,_,hc⟩ := he r hr
  have hh := hc t ht
  rwa [hz,show C*0+t=t by grind] at hh

/-- The variables P,T and v are exterior tension, interior variation and
a nonnegative amount of excess in the vacuum respectively. The last
alternative is where the single-phase Wulff equality and the passage to
actual particle and area integrals must be justified. -/
structure ProfileData (B : Bulk R) (root : R → R) (S : Surface R)
    (X : Nat → Config R) (h : Nat → Nat) (e : R) where
  Pext : R
  T : R
  v : R
  variation : 0 ≤ T
  vacuum : 0 ≤ v
  atomic : 6*Pext + T + 6*v ≤ 6*e
  polygonal : ∀ M, 0 < M → (∀ x, wulff S.c x → root (norm2 x) ≤ M) →
    FrontApproximation S.A B.b (Pext+M*T/10)
  zeroVariation : T = 0 → Pext = leading B root S →
    SplitWitness S.A B.b Pext ∨
    (∃ p u, unit u ∧ jointAlong B root S X h p u ∧
      ExteriorControl root X h p (crystal B root S.c S.A u) v)

def ProfilesAvailable (B : Bulk R) (root : R → R) (S : Surface R) (F : Nat → R) : Prop :=
  ∀ X, GroundSequence B F X → ∀ f, Increasing f → ∀ e,
    limit (fun j => excess B root F (f j)) e → 0 ≤ e → e ≤ upperC B →
    ∃ g, Increasing g ∧ Nonempty (ProfileData B root S X (fun j => f (g j)) e)

variable {B : Bulk R} {root : R → R} {S : Surface R} {F : Nat → R}

theorem boundedFront {X : Nat → Config R} {h : Nat → Nat} {e : R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (H : ProfileData B root S X h e) :
    FrontApproximation S.A B.b (H.Pext+(7333/5000)*H.T/10) := by
  apply H.polygonal _ (by grind)
  intro x hx
  have := (radiusFromCell hr hb hs.1 hx).1
  have := divCancel (7333:R) 5000 (by grind)
  grind

theorem profileMargin {X : Nat → Config R} {h : Nat → Nat} {e : R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (H : ProfileData B root S X h e) :
    50*leading B root S + H.T + 50*H.v ≤ 50*e := by
  have hu := isoperimetryFromFront hr hs.2.1 hb.1 (boundedFront hr hb hs H)
  have hq := divCancel ((7333/5000)*H.T) 10 (by grind)
  have he := H.atomic
  have heq := divCancel (7333:R) 5000 (by grind)
  have ht := Selection.margin (B := leading B root S) (e := e-H.v)
    (P := H.Pext) (by grind : 15*((7333:R)/5000) < 22) H.variation (by grind) (by unfold leading; grind)
  grind

theorem profiledSubsequence (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    (hi : InteriorBound S.c) (hu : Underfilled B root S) (hp : ProfilesAvailable B root S F)
    {X : Nat → Config R} (hx : GroundSequence B F X) {f : Nat → Nat} (hf : Increasing f) :
    ∃ g p u, Increasing g ∧ unit u ∧
      limit (fun j => excess B root F (f (g j))) (leading B root S) ∧
      jointAlong B root S X (fun j => f (g j)) p u ∧
      ∀ d : R, 0 < d → Eventually (fun j => closeSets
        ((X (f (g j))).map (relocate root (f (g j)) (p j))) (crystal B root S.c S.A u) d) := by
  obtain ⟨g,e,hg,he,h0,h1⟩ := energyExtraction hr hb hm hbulk hf
  have hfg := increaseComp hf hg
  obtain ⟨k,hk,⟨H⟩⟩ := hp X hx _ hfg e he h0 h1
  have up := recoveryLimit hr hb hu hm hfg he
  have lo := profileMargin hr hb hs H
  have hT := H.variation
  have hV := H.vacuum
  have ht : H.T = 0 := by grind
  have hv : H.v = 0 := by grind
  have hev : e = leading B root S := by grind
  have hext : H.Pext = leading B root S := by
    have hu' := isoperimetryFromFront hr hs.2.1 hb.1 (boundedFront hr hb hs H)
    have he' := H.atomic
    rw [ht] at hu'
    have : (7333/5000)*0/10 = 0 := by grind
    unfold leading at *
    grind
  rcases H.zeroVariation ht hext with hsplit|⟨p,u,hun,hj,hc⟩
  · have := splitStrict hr hs.2.1 hsplit
    unfold leading at hext
    grind
  · refine ⟨fun j => g (k j),p,u,increaseComp hg hk,hun,?_,hj,?_⟩
    · rw [← hev]
      exact along he hk
    · exact fullHausdorff hr hb hs hi hm hun hx (increaseComp hf (increaseComp hg hk)) hj
        (zeroExteriorControl hc hv)

theorem concludeAbstractTarget (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    (hi : InteriorBound S.c) (hu : Underfilled B root S) (hp : ProfilesAvailable B root S F) :
    expansion B root S F ∧
      ∀ X, GroundSequence B F X → shape B root S X ∧ synchronized B root S X := by
  constructor
  · let X := fun n => Classical.choose (hm n).1
    have hx : GroundSequence B F X := fun n => Classical.choose_spec (hm n).1
    intro d hd
    apply subseqCriterion
    intro f hf
    obtain ⟨g,_,_,hg,_,he,_⟩ := profiledSubsequence hr hb hs hm hbulk hi hu hp hx hf
    exact ⟨g,hg,he d hd⟩
  · intro X hx
    have h : synchronized B root S X := by
      intro f hf
      obtain ⟨g,p,u,hg,hun,_,hj,hH⟩ := profiledSubsequence hr hb hs hm hbulk hi hu hp hx hf
      exact ⟨g,p,u,hg,hun,hj,hH⟩
    exact ⟨synchronizedShape h,h⟩

/-- The remaining obligations on this route. In particular the existence
of ProfileData is open and includes compactness, comparison of energy,
geometric realization of the fronts, rigidity and control of the vacuum. -/
def ContinuumInputs (B : Bulk R) (root : R → R) (F : Nat → R) : Prop :=
  ∀ c, CellLaw B root c → RectangleComparison c ∧
    ∀ A, (Surface.mk c A).correct B root →
      PolygonTests18 B c ∧ ProfilesAvailable B root ⟨c,A⟩ F

def AbstractInputs : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (root : K → K), RealField K root →
    Packing11 K ∧ ∀ B : Bulk K, B.correct →
      Nonempty (Comparison B root) ∧
      (sharpBulk B → ∀ F : Nat → K, (∀ n, minimum B n (F n)) → ContinuumInputs B root F)

theorem reduceAbstractTarget : AbstractInputs → AbstractPaperTarget := by
  intro pending K _ _ _ _ _ _ root hr
  obtain ⟨B,hB⟩ := bulkExists hr
  obtain ⟨F,hm⟩ := minimumSequence hr hB
  obtain ⟨hnear,hnext⟩ := pending K root hr
  obtain ⟨⟨k⟩,hrest⟩ := hnext B hB
  have hbulk := finiteSharp hr hB hnear k
  obtain ⟨c,hc⟩ := cellLawExists hr hB hbulk
  obtain ⟨hrc,hcont⟩ := hrest hbulk F hm c hc
  have hi := interiorFromRectangles hr hB hc hrc
  obtain ⟨A,hS⟩ := surfaceCorrect hr hc hi
  obtain ⟨ht,hp⟩ := hcont A hS
  have hu := underfilledFrom18 hr hB hS ht
  exact ⟨B,⟨c,A⟩,F,hB,hS,hm,concludeAbstractTarget hr hB hS hm hbulk hi hu hp⟩

end
end PlanarLJ.Model
