import CapEarsPrice
import CapPushDraw

open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

variable {X : Config ℝ} {a b c : Pt}

/-- Every good triple in the label definition is among the triangles
controlled by the assignment. This inclusion needs only wide spacing. -/
theorem Delaunay.of_good (hw : Wide X) (hg : GoodTriple X a b c) : Delaunay X a b c := by
  obtain ⟨o,⟨h₁,h₂⟩,he⟩ := goodEmptyDisk hw hg
  obtain ⟨ha,hb,hc,hl,_⟩ := hg
  refine ⟨ha,hb,hc,hl,o,by rwa [distSymm a o,distSymm b o],
    by rwa [distSymm a o,distSymm c o],?_⟩
  intro d hd
  rw [distSymm a o,distSymm d o]
  by_cases h : d = a
  · rw [h]
  by_cases h' : d = b
  · rw [h',h₁]
  by_cases h'' : d = c
  · rw [h'',h₂]
  exact (he d hd h h' h'').le

theorem bond_short (h : bond a b) : len a b < 112/100 := by
  nlinarith only [len_sq a b,h.2]

theorem edgeFlux_bond (X : Config ℝ) (h : bond a b) :
    edgeFlux X a b = Flux.shortFlux (asComplex b - asComplex a) :=
  edgeFlux_short X (bond_short h)

theorem good_toll (h : bond a b) : toll a b = 36*penal Real.sqrt (d2 a b) := by
  have hp : 0 ≤ len a b := Real.sqrt_nonneg _
  have hl : 93/100 ≤ len a b := by nlinarith only [hp,len_sq a b,h.1]
  have hu : len a b < 131/100 := by linarith only [bond_short h]
  rw [toll,Flux.score,if_pos hu,if_neg hl.not_gt,penal,
    show len a b^8 = (d2 a b)^4 by rw [← len_sq,← pow_mul]]
  rfl

/-- The certified face budget directly gives a quadratic circulation
bound on the actual good faces, with no differentiability hypothesis. -/
theorem edgeFlux_good (hs : Loose X) (hg : GoodTriple X a b c) :
    ‖edgeFlux X a b + edgeFlux X b c + edgeFlux X c a‖ ≤
      104*(penal Real.sqrt (d2 a b)+penal Real.sqrt (d2 b c)+penal Real.sqrt (d2 c a)) := by
  have hw : Wide X := fun x hx y hy hn => by linarith only [hs x hx y hy hn]
  have ht := edgeFlux_face hs (Delaunay.of_good hw hg)
  rw [good_toll hg.2.2.2.2.1,good_toll hg.2.2.2.2.2.1,good_toll hg.2.2.2.2.2.2] at ht
  linarith only [ht]

namespace Drawing

def ofMesh (X : Config ℝ) (E : Pt → Pt → Prop) {n : ℕ} (part : Fin n → Piece) : Drawing :=
  ⟨E,n,part,edgeFlux X⟩

/-- For geometric pieces the incidence conditions suffice. In particular
neither the assignment nor its price is a premise on the mesh. -/
theorem valid_of_mesh (hs : Loose X) {E : Pt → Pt → Prop} (he : Extends X E)
    {n : ℕ} {part : Fin n → Piece} (hm : ∀ i, (part i).OnMesh X)
    (hg : ∀ i, (part i).Shape) (hc : (ofMesh X E part).Counts X) :
    (ofMesh X E part).Valid X :=
  ⟨he,fun i => (hm i).site,hg,fun i => Piece.price_of_mesh hs (hm i),hc⟩

end Drawing
end PlanarLJ.Cap.Push
