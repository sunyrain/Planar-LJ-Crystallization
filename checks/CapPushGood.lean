import CapPushFit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Classical

def Piece.Good : Piece → Prop
  | face a b c _ _ _ => bond a b ∧ bond b c ∧ bond c a
  | side _ _ _ _ | lone _ _ | hull _ _ _ _ => False

def Piece.triple : Piece → Triple
  | face a b c _ _ _ => (a,b,c)
  | side a _ _ _ | lone a _ | hull a _ _ _ => (a,a,a)

def Drawing.goodSlots (R : Drawing) : Finset (Fin R.n) :=
  Finset.univ.filter (fun i => (R.part i).Good)

/-- Least initial vertex on each triangle. For a hull sector (a,b,c)
the hull is traversed as b,a,c, hence no point lies to the left of ab. -/
def Tile.Pointed (X : Config ℝ) : Tile → Prop
  | triangle a b c => lex a b ∧ lex a c
  | rim a b _ => ∀ x ∈ X, ¬leftOf a b x

def Mesh.Pointed (M : Mesh) (X : Config ℝ) : Prop := ∀ t ∈ M.tiles, t.Pointed X

variable {X : Config ℝ} {M : Mesh} {a b c d : Pt}

theorem Piece.Good.isTriple {g : Piece} (h : g.Good) (hg : g.OnMesh X) :
    GoodTriple X g.triple.1 g.triple.2.1 g.triple.2.2 := by
  cases g with
  | face a b c α β γ => exact ⟨hg.first,hg.second,hg.third,hg.ccw,h⟩
  | side | lone | hull => contradiction

theorem Mesh.Valid.nodup (H : M.Valid X) (hn : X.Nodup) : M.tiles.Nodup := by
  have hd : (darts X M.E).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun a _ => List.Nodup.map (fun _ _ he => (Prod.mk.inj he).2) (hn.filter _),?_⟩
    apply List.Pairwise.imp _ hn
    intro a b h t ht ht'
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨v,_,he⟩ := List.mem_map.mp ht'
    exact h (Prod.mk.inj he).1.symm
  have hs := List.Nodup.of_map _ (H.fans.first.nodup_iff.mpr hd)
  apply List.Pairwise.imp _ (List.nodup_flatMap.mp hs).2
  intro t u ht he
  subst u
  cases t <;> exact ht List.mem_cons_self List.mem_cons_self

theorem gabriel_of_bond (hs : Loose X) (ha : a ∈ X) (hb : b ∈ X) (he : bond a b) :
    Gabriel X a b := by
  have hn : a ≠ b := by
    rintro rfl
    norm_num [bond,d2,norm2,csub,dot] at he
  refine ⟨hn,by unfold short; linarith only [he.2],?_⟩
  intro z hz h₁ h₂
  linarith only [he.2,hs a ha z hz h₁.symm,hs b hb z hz h₂.symm]

/-- A good face cannot be replaced by a different diagonal at a tie. -/
theorem good_extension (hs : Loose X) (hg : GoodTriple X a b c)
    (hd : Delaunay X a b d) : c = d := by
  have hw : Wide X := fun _ hx _ hy hn => by linarith only [hs _ hx _ hy hn]
  have he : Flux.Ear (complexSites X) (asComplex a) (asComplex b) (asComplex c) :=
    ⟨(Delaunay.of_good hw hg).complex,by rw [← len_complex]; exact bond_short hg.2.2.2.2.2.1,
      by rw [← len_complex]; exact bond_short hg.2.2.2.2.2.2⟩
  have h := he.unique (complex_spaced hs) hd.complex
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

private theorem lex_neq (h : lex a b) : ¬lex b a := by unfold lex at *; grind

theorem Mesh.Valid.contains (H : M.Valid X) (hs : Loose X) (hp : M.Pointed X)
    (ht : (a,b,c) ∈ triples X) : Tile.triangle a b c ∈ M.tiles := by
  obtain ⟨hg,ha,hc⟩ := mem_triples.mp ht
  change GoodTriple X a b c at hg
  change lex a b at ha
  change lex a c at hc
  have hd := gabriel_of_bond hs hg.1 hg.2.1 hg.2.2.2.2.1
  have hm : (a,b) ∈ darts X M.E := List.mem_flatMap.mpr
    ⟨a,hg.1,List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨hg.2.1,@decide_eq_true _ (Classical.propDecidable _) ⟨hd.1,H.extend _ hg.1 _ hg.2.1 hd⟩⟩,rfl⟩⟩
  obtain ⟨s,hm',he⟩ := List.mem_map.mp (H.fans.first.mem_iff.mpr hm)
  obtain ⟨t,ht',hs'⟩ := List.mem_flatMap.mp hm'
  have h₁ := H.triangles t ht'
  have h₂ := hp t ht'
  cases t with
  | triangle x y z =>
    simp [Tile.sectors] at hs'
    rcases hs' with rfl|rfl|rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [good_extension hs hg h₁]
      exact ht'
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hh := good_extension hs hg h₁.rot
      subst c
      exact (lex_neq hc h₂.1).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact (lex_neq ha h₂.2).elim
  | rim x y z =>
    obtain rfl := List.mem_singleton.mp hs'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (h₂ _ hg.2.2.1 hg.2.2.2.1).elim

private def Tile.selected : Tile → Prop
  | triangle a b c => bond a b ∧ bond b c ∧ bond c a
  | rim _ _ _ => False

private def Tile.triple : Tile → Triple
  | triangle a b c => (a,b,c)
  | rim a b c => (a,b,c)

variable {A : Type} [AddCommMonoid A]

private theorem Tile.reduce (t : Tile) (f : Triple → A) :
    (t.pieces.map fun g => if g.Good then f g.triple else 0).sum =
    if t.selected then f t.triple else 0 := by
  cases t with
  | rim a b c => simp [pieces,outer,Piece.Good,selected]
  | triangle a b c =>
    by_cases h : bond a b ∧ bond b c ∧ bond c a
    · have h₁ : len a b < 21/10 := by linarith only [bond_short h.1]
      have h₂ : len b c < 21/10 := by linarith only [bond_short h.2.1]
      simp [pieces,splitFace,h₁,h₂,whole,Piece.Good,Piece.triple,selected,triple,h]
    rw [if_neg (show ¬(triangle a b c).selected from h),pieces,splitFace]
    split_ifs <;> simp [joined,alone,whole,Piece.Good,h]

/-- The unweighted sum over the good pieces is exactly the sum over
the original label witnesses. This is independent of cocircular choices. -/
theorem Mesh.Valid.good_sum (H : M.Valid X) (hn : X.Nodup) (hs : Loose X)
    (hp : M.Pointed X) (f : Triple → A) :
    (∑ i ∈ (M.draw X).goodSlots, f ((M.draw X).part i).triple) = ∑ t ∈ triples X, f t := by
  let F := fun g : Piece => if g.Good then f g.triple else 0
  have he : (∑ i, F ((M.draw X).part i)) = (M.pieces.map F).sum :=
    Fin.sum_univ_fun_getElem M.pieces F
  rw [Drawing.goodSlots,Finset.sum_filter]
  change (∑ i, F ((M.draw X).part i)) = _
  rw [he,pieces,map_flat_sum,List.map_congr_left (fun t _ => t.reduce f),
    ← List.sum_toFinset _ (H.nodup hn),← Finset.sum_filter]
  apply Finset.sum_bij (fun t _ => t.triple)
  · intro t ht
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp ht
    have he' := H.triangles t (List.mem_toFinset.mp hm)
    have ho := hp t (List.mem_toFinset.mp hm)
    cases t with
    | triangle a b c =>
      exact mem_triples.mpr ⟨⟨he'.first,he'.second,he'.third,he'.ccw,hg⟩,ho⟩
    | rim => contradiction
  · intro t ht u hu he'
    have h₁ := (Finset.mem_filter.mp ht).2
    have h₂ := (Finset.mem_filter.mp hu).2
    cases t <;> cases u <;> simp_all only [Tile.triple,Tile.selected,Prod.mk.injEq]
  · rintro ⟨a,b,c⟩ ht
    refine ⟨Tile.triangle a b c,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (H.contains hs hp ht),?_⟩,rfl⟩
    exact (mem_triples.mp ht).1.2.2.2.2
  · intros; rfl

end PlanarLJ.Cap.Push
