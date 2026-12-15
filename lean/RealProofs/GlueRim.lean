import GlueCopies
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- A thin part of the fixed collar. Only here can images overlap. -/
def rim (ν : Pt) (l : ℝ) (x : Pt) : Prop :=
  dot x ν ≤ -l/2+14 ∨ cross ν x ≤ -l/2+14 ∨ l/2-14 ≤ cross ν x

structure GlueSize (l m : ℝ) : Prop where
  mlo : 20 ≤ m
  collar : m+20 ≤ Real.sqrt l
  long : 2*m+100 ≤ l

theorem GlueSize.large {l m : ℝ} (hg : GlueSize l m) : 100 ≤ l := by
  linarith only [hg.mlo,hg.long]

theorem rim_close {ν x y : Pt} (hu : unit ν) {l m : ℝ} (hg : GlueSize l m)
    (hr : rim ν l x) (hd : d2 x y ≤ m*m) : ¬ interiorBox Real.sqrt ν l y := by
  have h := projections (frame hu) (by linarith [hg.mlo] : 0 ≤ m) hd
  simp only [interiorBox,abs_modR]
  intro hy
  rcases hr with hn|ht|ht
  · linarith only [h.1.1,hy.1,hn,hg.collar,neg_le_abs (dot y ν)]
  · linarith only [h.2.1,hy.2,ht,hg.collar,neg_le_abs (cross ν y)]
  · linarith only [h.2.2,hy.2,ht,hg.collar,le_abs_self (cross ν y)]

theorem rim_frozen {B : Bulk ℝ} {ν x : Pt} {l m : ℝ} {X : Config ℝ} (hu : unit ν)
    (hg : GlueSize l m) (hc : admissibleCell B Real.sqrt ν l X)
    (hr : rim ν l x) (hx : x ∈ X) : Lattice B.b x := by
  have he : d2 x x ≤ m*m := by simpa [d2,norm2,csub,dot] using mul_self_nonneg m
  exact referenceLattice ((hc.2.2.1 x (hc.2.1 x hx) (rim_close hu hg hr he)).mp hx)

private theorem near_step {B : Bulk ℝ} {ν a d x y : Pt} {l : ℝ} (hu : unit ν)
    (hl : 100 ≤ l) (hs : Stride B ν l a d) {k : CopyId} (hk : k.1 ≠ 0 ∨ k.2 = true)
    (hx : inSquare ν l x) (hy : inSquare ν l y) (hd : d2 x (place a d k y) ≤ 1) :
    rim ν l x := by
  obtain ⟨hn,ht⟩ := projections (frame hu) (by norm_num : (0:ℝ) ≤ 1)
    (show d2 x (place a d k y) ≤ 1*1 by linarith)
  rw [place_y] at ht
  rw [place_n] at hn
  obtain ⟨-,⟨x₁,x₂⟩⟩ := hx
  obtain ⟨⟨y₁,_⟩,⟨y₂,y₃⟩⟩ := hy
  have ht' : -(l+3) ≤ (k.1:ℝ)*cross ν a ∧ (k.1:ℝ)*cross ν a ≤ l+3 := by
    split at ht <;> constructor <;> linarith only [ht,x₁,x₂,y₂,y₃,hs.dy]
  have hpos : 0 ≤ cross ν a := by linarith [hs.ay]
  have h₁ : -1 ≤ k.1 := by
    by_contra! h
    have h' : (k.1:ℝ) ≤ -2 := by exact_mod_cast (show k.1 ≤ -2 by omega)
    linarith only [hl,ht',hs.ay,mul_le_mul_of_nonneg_right h' hpos]
  have h₂ : k.1 ≤ 1 := by
    by_contra! h
    have h' : (2:ℝ) ≤ k.1 := by exact_mod_cast (show 2 ≤ k.1 by omega)
    linarith only [hl,ht',hs.ay,mul_le_mul_of_nonneg_right h' hpos]
  by_cases he : k.2 = true
  · left
    rw [if_pos he] at hn
    have hk' : k.1 = -1 ∨ k.1 = 0 ∨ k.1 = 1 := by omega
    rcases hk' with he'|he'|he' <;> rw [he'] at hn <;> norm_num at hn <;>
      linarith only [hn,hs.dn,hs.an,y₁]
  rw [if_neg he] at ht
  have hk' := hk.resolve_right he
  rcases (show k.1 = -1 ∨ k.1 = 1 by omega) with e|e
  · right; left
    rw [e] at ht
    norm_num at ht
    linarith only [ht,y₃,hs.ay]
  · right; right
    rw [e] at ht
    norm_num at ht
    linarith only [ht,y₂,hs.ay]

theorem near_rim {B : Bulk ℝ} {ν a d x y : Pt} {l : ℝ} (hu : unit ν)
    (hl : 100 ≤ l) (hs : Stride B ν l a d) {i j : CopyId} (hij : i ≠ j)
    (hx : inSquare ν l x) (hy : inSquare ν l y)
    (hd : d2 (place a d i x) (place a d j y) ≤ 1) : rim ν l x := by
  obtain ⟨k,hk,he⟩ := relative_copy a d i j hij
  rw [he,place_d2] at hd
  exact near_step hu hl hs hk hx hy hd

theorem between_copies {B : Bulk ℝ} {ν a d x y : Pt} {l m : ℝ} {X : Config ℝ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) {i j : CopyId} (hij : i ≠ j)
    (hx : x ∈ X) (hy : y ∈ X) (hne : place a d i x ≠ place a d j y) :
    1 ≤ d2 (place a d i x) (place a d j y) := by
  by_contra! hd
  have h₁ := near_rim hu hg.large hs hij (hc.2.1 x hx) (hc.2.1 y hy) hd.le
  have h₂ := near_rim hu hg.large hs hij.symm (hc.2.1 y hy) (hc.2.1 x hx)
    ((distSymm _ _).le.trans hd.le)
  exact hd.not_ge (latticeSep hb.2.1 (place_lattice hs i (rim_frozen hu hg hc h₁ hx))
    (place_lattice hs j (rim_frozen hu hg hc h₂ hy)) hne)

theorem copies_sep {B : Bulk ℝ} {ν a d : Pt} {l m : ℝ} {X : Config ℝ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (N : ℕ) :
    Sep (855/1000) (copies a d X N).toList := by
  refine ⟨Finset.nodup_toList _,?_⟩
  intro v hv w hw hn
  obtain ⟨i,_,x,hx,rfl⟩ := mem_copies.mp (Finset.mem_toList.mp hv)
  obtain ⟨j,_,y,hy,rfl⟩ := mem_copies.mp (Finset.mem_toList.mp hw)
  by_cases he : i = j
  · subst j
    rw [place_d2]
    have hne : x ≠ y := fun h => hn (congrArg _ h)
    linarith only [hc.2.2.2 x y (Or.inl hx) (Or.inl hy) hne]
  linarith only [between_copies hb hu hg hs hc he hx hy hn]

end PlanarLJ.RealCheck
