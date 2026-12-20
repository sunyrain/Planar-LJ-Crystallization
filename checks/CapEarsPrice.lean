import CapEars
import CapPushPiece

open PlanarLJ.Model PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

def asComplex (a : Pt) : ℂ := ⟨a.1,a.2⟩

def complexSites (X : Config ℝ) : Set ℂ := {z | ∃ a ∈ X, asComplex a = z}

theorem len_complex (a b : Pt) : len a b = ‖asComplex b - asComplex a‖ := by
  rw [len_symm,len,show d2 b a = ‖asComplex b - asComplex a‖^2 by
    rw [Complex.sq_norm,Complex.normSq_apply]; rfl,Real.sqrt_sq (norm_nonneg _)]

variable {X : Config ℝ} {a b c : Pt}

theorem complex_spaced (hs : Loose X) : Flux.Spaced (complexSites X) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  have hn : x ≠ y := fun e => h (congrArg asComplex e)
  rw [← len_complex]
  have hp : 0 ≤ len x y := Real.sqrt_nonneg _
  nlinarith only [hp,len_sq x y,hs x hx y hy hn]

/-- Empty open circumdisc in the original list model. -/
structure Delaunay (X : Config ℝ) (a b c : Pt) : Prop where
  first : a ∈ X
  second : b ∈ X
  third : c ∈ X
  ccw : leftOf a b c
  circle : ∃ o : Pt, d2 a o = d2 b o ∧ d2 a o = d2 c o ∧ ∀ d ∈ X, d2 a o ≤ d2 d o

theorem Delaunay.rot (h : Delaunay X a b c) : Delaunay X b c a := by
  obtain ⟨o,hb,hc,he⟩ := h.circle
  exact ⟨h.second,h.third,h.first,leftCyc h.ccw,o,hb.symm.trans hc,hb.symm,
    fun d hd => hb.symm.le.trans (he d hd)⟩

theorem Delaunay.complex (h : Delaunay X a b c) :
    Flux.Face (complexSites X) (asComplex a) (asComplex b) (asComplex c) := by
  obtain ⟨o,hb,hc,he⟩ := h.circle
  have hv (z : Pt) : ‖asComplex z - asComplex o‖ = Real.sqrt (d2 z o) := by
    rw [← len_complex,len_symm,len]
  refine ⟨⟨a,h.first,rfl⟩,⟨b,h.second,rfl⟩,⟨c,h.third,rfl⟩,h.ccw,asComplex o,
    by rw [hv,hv,hb],by rw [hv,hv,hc],?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [hv,hv]
  exact Real.sqrt_le_sqrt (he z hz)

def edgeFlux (X : Config ℝ) (a b : Pt) : ℂ :=
  Flux.assign (complexSites X) (asComplex a) (asComplex b)

theorem edgeFlux_neg (X : Config ℝ) (a b : Pt) : edgeFlux X b a = -edgeFlux X a b :=
  Flux.assign_neg _ _ _

theorem edgeFlux_short (X : Config ℝ) (hl : len a b < 112/100) :
    edgeFlux X a b = Flux.shortFlux (asComplex b - asComplex a) :=
  Flux.assign_short _ (by rwa [← len_complex])

theorem edgeFlux_cutoff (hs : Loose X) (hl : 21/10 ≤ len a b) : edgeFlux X a b = 0 :=
  Flux.assign_cutoff (complex_spaced hs) (by rw [← len_complex]; linarith)

theorem edgeFlux_edge (hs : Loose X) (ha : a ∈ X) (hb : b ∈ X) :
    ‖edgeFlux X a b‖ ≤ 26/9*(Dcost+toll a b) := by
  by_cases hn : a = b
  · subst b
    have he : len a a < 112/100 := by rw [len_complex,sub_self,norm_zero]; norm_num
    rw [edgeFlux_short X he,sub_self,Flux.shortFlux,Flux.scaled,zero_pow (by decide : 5 ≠ 0),
      mul_zero,norm_zero,Dcost]
    linarith only [toll_nonneg a a]
  have he : asComplex a ≠ asComplex b := by
    intro h
    exact hn (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have h := complex_spaced hs
  have hl := h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
  rw [edgeFlux,Dcost,toll,len_complex]
  linarith only [Flux.assign_edge h hl]

theorem edgeFlux_face (hs : Loose X) (h : Delaunay X a b c) :
    ‖edgeFlux X a b + edgeFlux X b c + edgeFlux X c a‖ ≤
      26/9*(toll a b+toll b c+toll c a) := by
  simp only [edgeFlux,toll,len_complex]
  exact Flux.assign_face (complex_spaced hs) h.complex

namespace Piece

/-- On a one-edge piece or on the hull only site membership is
needed. A three-site piece has the face's counterclockwise order. -/
def OnMesh (X : Config ℝ) : Piece → Prop
  | face a b c _ _ _ => Delaunay X a b c
  | side a b _ _ => a ∈ X ∧ b ∈ X
  | lone a _ => a ∈ X
  | hull a b c _ => a ∈ X ∧ b ∈ X ∧ c ∈ X

theorem OnMesh.site {g : Piece} (hg : OnMesh X g) : g.rep ∈ X := by
  cases g with
  | face _ _ _ _ _ _ => exact hg.first
  | side _ _ _ _ => exact hg.1
  | lone _ _ => exact hg
  | hull _ _ _ _ => exact hg.1

theorem price_of_mesh (hs : Loose X) {g : Piece} (hg : OnMesh X g) :
    g.Price (edgeFlux X) := by
  cases g with
  | face _ _ _ _ _ _ => exact edgeFlux_face hs hg
  | side _ _ _ _ => exact edgeFlux_edge hs hg.1 hg.2
  | lone _ _ => trivial
  | hull _ _ _ _ =>
    exact ⟨edgeFlux_edge hs hg.1 hg.2.1,edgeFlux_edge hs hg.2.2 hg.1⟩

end Piece
end PlanarLJ.Cap.Push
