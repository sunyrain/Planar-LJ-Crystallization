import LJ.Reduction
/-!
The subsequence, translations and rotation must be
the same for Hausdorff distance, empirical measures and orientation fields.
The target states no packing or kernel hypotheses. It preserves the field,
quadrature and label conventions of the original Model specification.
-/
namespace PlanarLJ.Model
open Std Lean.Grind Classical PlanarLJ.Analysis PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def synchronized (B : Bulk R) (root : R → R) (S : Surface R) (X : Nat → Config R) : Prop :=
  ∀ f : Nat → Nat, Increasing f →
    ∃ (g : Nat → Nat) (p : Nat → P R) (u : P R), Increasing g ∧ unit u ∧
      jointAlong B root S X (fun j => f (g j)) p u ∧
      ∀ d : R, 0 < d → Eventually (fun j => closeSets
        ((X (f (g j))).map (relocate root (f (g j)) (p j))) (crystal B root S.c S.A u) d)

def AbstractPaperTarget : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (root : K → K), RealField K root →
    ∃ (B : Bulk K) (S : Surface K) (F : Nat → K), B.correct ∧ S.correct B root ∧
      (∀ n, minimum B n (F n)) ∧ expansion B root S F ∧
      ∀ X, GroundSequence B F X → shape B root S X ∧ synchronized B root S X

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem synchronizedShape {B : Bulk R} {root : R → R} {S : Surface R} {X : Nat → Config R}
    (h : synchronized B root S X) : shape B root S X := by
  intro d hd
  apply subseqCriterion
  intro f hf
  obtain ⟨g,p,u,hg,hu,_,hH⟩ := h f hf
  obtain ⟨N,hN⟩ := hH d hd
  exact ⟨g,hg,N,fun j hj => ⟨p j,u,hu,hN j hj⟩⟩

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem synchronizedJoint {B : Bulk R} {root : R → R} {S : Surface R} {X : Nat → Config R}
    (h : synchronized B root S X) : joint B root S X := by
  intro f hf
  obtain ⟨g,p,u,hg,hu,hj,_⟩ := h f hf
  exact ⟨g,p,u,hg,hu,hj⟩

theorem synchronizedFrom {B : Bulk R} {root : R → R} {S : Surface R} {F : Nat → R}
    (hr : RealField R root) (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hbulk : sharpBulk B) (hs : S.correct B root) (hc : InteriorBound S.c)
    (H : Obligations B root S F) {X : Nat → Config R}
    (hx : GroundSequence B F X) : synchronized B root S X := by
  intro f hf
  obtain ⟨g,a,hg,hp,hl⟩ := extractProfile hr hb hm hbulk H hx hf
  obtain ⟨ht,he,ho⟩ := saturation H (increaseComp hf hg) hp hl
  obtain ⟨p,u,hu,hj⟩ := H.rigidity X _ a hp ht ho
  have hv := H.vacuum X _ a hp he p u hu hj
  exact ⟨g,p,u,hg,hu,hj,fullHausdorff hr hb hs hc hm hu hx (increaseComp hf hg) hj hv⟩

theorem targetOfMissingAnalysis : MissingAnalysis → AbstractPaperTarget := by
  intro pending K _ _ _ _ _ _ root hr
  obtain ⟨B,hB⟩ := bulkExists hr
  obtain ⟨F,hm⟩ := minimumSequence hr hB
  obtain ⟨hnear,hnext⟩ := pending K root hr
  obtain ⟨⟨k⟩,hrest⟩ := hnext B hB F hm (Grid.surfaceUpper hr hB hm)
  have hbulk := finiteSharp hr hB hnear k
  obtain ⟨c,hc⟩ := cellLawExists hr hB hbulk
  obtain ⟨hi,hprof⟩ := hrest hbulk c hc
  obtain ⟨A,hS⟩ := surfaceCorrect hr hc hi
  obtain ⟨H⟩ := hprof A hS
  refine ⟨B,⟨c,A⟩,F,hB,hS,hm,expandFrom hr hB hm hbulk H,?_⟩
  intro X hx
  have hh := synchronizedFrom hr hB hm hbulk hS hi H hx
  exact ⟨synchronizedShape hh,hh⟩

end
end PlanarLJ.Model
