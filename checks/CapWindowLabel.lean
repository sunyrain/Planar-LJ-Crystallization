import CapWindowCover
import CapWindowArea
import CapStokesError
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {Y : Layer} {n m : ℕ} {a b c x e : Pt} {B : Bulk ℝ}

private theorem index_pos (hε : Y.ε = 1/√(n:ℝ)) : 0 < n := by
  by_contra! h
  have hp := Y.pos
  simp [hε,show n = 0 by omega] at hp

private theorem vertex_near (hg : GoodTriple Y.X a b c) (ho : OpenTri a b c x) : len a x ≤ 3 := by
  have hm (u : Pt) : relocate Real.sqrt 1 origin u = u := by
    ext <;> simp [relocate,natR_real,csub,scale,origin]
  have hf : x ∈ openFace 1 origin a b c := by
    simpa only [openFace,hm,Set.mem_setOf_eq] using ho
  have ht := openFace_near hg (Or.inl rfl) hf
  rw [hm,dist_comm] at ht
  norm_num at ht
  apply len_le (by norm_num)
  exact (d2_sup _ _).2.trans (by nlinarith only [dist_nonneg (x:=a) (y:=x),ht])

private theorem unit_away (h : unit x) : 1/2 ≤ dist x origin := by
  have he : d2 x origin = 1 := by simpa [d2,origin,csub] using h
  nlinarith only [he,(d2_sup x origin).2,show 0 ≤ dist x origin from dist_nonneg]

private theorem face_witness_of_open (hε : Y.ε = 1/√(n:ℝ))
    (hg : GoodTriple Y.X a b c) (ho : OpenTri a b c (preimageY Y x)) :
    ∃ v, labelWitness Real.sqrt n Y.p Y.X x v := by
  have hh (u v : Pt) (h : leftOf u v (preimageY Y x)) :
      leftOf (relocate Real.sqrt n Y.p u) (relocate Real.sqrt n Y.p v) x := by
    have hx : relocate Real.sqrt n Y.p (preimageY Y x) = x := by
      have hy := preimage_point Y x
      rwa [Layer.point,hε,← natR_real] at hy
    change 0 < turn _ _ x
    rw [← hx,turn_relocate]
    exact div_pos h (by exact_mod_cast index_pos hε)
  have hf : x ∈ openFace n Y.p a b c := ⟨hh a b ho.1,hh b c ho.2.1,hh c a ho.2.2⟩
  rcases Triangulation.least_vertex hg.2.2.2.1 with h|h|h
  · exact ⟨_,face_witness (t := (a,b,c)) (mem_triples.mpr ⟨hg,h⟩) hf⟩
  · exact ⟨_,face_witness (t := (b,c,a)) (mem_triples.mpr ⟨goodCyc hg,h⟩)
      ⟨hf.2.1,hf.2.2,hf.1⟩⟩
  exact ⟨_,face_witness (t := (c,a,b)) (mem_triples.mpr ⟨goodCyc (goodCyc hg),h⟩)
    ⟨hf.2.2,hf.1,hf.2.1⟩⟩

def cutoff (m : ℕ) := min (1/2:ℝ) (tolerance m ^ 6 / 2)

theorem cutoff_pos (m : ℕ) : 0 < cutoff m := by
  have h := tolerance_pos m
  unfold cutoff
  positivity

theorem window_at (hb : B.correct) (he : unit e) (hs : Loose Y.X)
    (hε : Y.ε = 1/√(n:ℝ)) (hu : OffLines Y.X (preimageY Y x))
    (hr : Regular Y.X (tolerance m) (radius m) (preimageY Y x)) :
    (dist (label Real.sqrt n Y.p Y.X x) origin < cutoff m →
      EmptyNear Y m (preimageY Y x)) ∧
    (dist (label Real.sqrt n Y.p Y.X x) (sixth e) < cutoff m →
      Matched B Y m e (preimageY Y x)) := by
  have hg : cutoff m ≤ 1/2 := min_le_left _ _
  rcases labelRegular realField (index_pos hε) (Stokes.loose_wide hs) Y.p x with
    ⟨h₀,hn⟩|⟨h₁,a,b,c,_,hf,_,ho,hz⟩
  · constructor
    · intro _ y hy
      by_contra! hd
      obtain ⟨p,q,r,hh,h'⟩ := covered hr hu hy hd
      exact hn (face_witness_of_open hε hh h')
    intro hd
    rw [h₀,dist_comm] at hd
    have he' := unitSixth (v:=e) (by rw [show norm2 e = 1 from he]; norm_num)
    exact False.elim ((unit_away he').not_gt (hd.trans_le hg))
  refine ⟨fun h => False.elim ((unit_away h₁).not_gt (h.trans_le hg)),?_⟩
  intro hd
  have hp : unscale Real.sqrt n Y.p x = preimageY Y x := by
    simp only [unscale,preimageY,plusP,hε,natR_real,one_div,inv_inv]
  rw [hp] at ho
  rw [hz] at hd
  exact matched hb he hs hr hf.1 (vertex_near hf ho) hf.2.1 hf.2.2.2.2.1
    (hd.trans_le (min_le_right _ _))

end PlanarLJ.Cap.Window
