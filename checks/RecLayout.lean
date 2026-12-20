import RecTiles
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

abbrev Face (P : Poly) := {ν // ν ∈ P.F}
abbrev Slot (P : Poly) := Face P × ℤ

/-- The cutoff is integral. The coefficient covers both sides of every
seam and the retained shallow sites between neighbouring panels. -/
structure Piece (B : Bulk ℝ) (ν : Pt) extends Patch where
  ok : admissibleCell B Real.sqrt ν l X
  wide : GlueSize l ((m:ℝ)+5)
  size : GlueSize l m

def Piece.bill {ν : Pt} (p : Piece B ν) :=
  cellPartial B ν p.l p.X p.k + 10000 * patchLoss p.l p.m

variable {J : ℕ} {ε : ℝ}

structure Layout (B : Bulk ℝ) (P : Poly) (J : ℕ) (ε : ℝ) where
  p : ∀ v : Face P, Piece B v.val
  L : ℝ
  bound : ∀ v, (p v).l ≤ L
  deep : ∀ v, (J:ℝ) ≤ (p v).m
  price : ∀ v, (p v).bill ≤ (1+ε)*((p v).l*P.c v.val)

theorem layout_exists (hc : CellLaw B Real.sqrt P.c) (J : ℕ) (he : 0 < ε) :
    Nonempty (Layout B P J ε) := by
  have step (v : Face P) : ∃ p : Piece B v.val, (J:ℝ) ≤ p.m ∧
      p.bill ≤ (1+ε)*(p.l*P.c v.val) := by
    have hp := absolute_unit v.property
    let δ := ε*P.c v.val/2
    have hd : 0 < δ := by unfold δ; positivity
    let a := (J:ℝ)+30+20000000000/δ
    have ha : (J:ℝ)+30 ≤ a := le_add_of_nonneg_right (by positivity)
    have h0 : 20 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) J]
    obtain ⟨l,hl,X,hx,k,hk⟩ := near_tension (hc _ (P.normal _ v.property)) hd ((a+1)^3)
      (pow_pos (by linarith) 3)
    obtain ⟨m,hm,hl',hu⟩ := cube_scale (l := l) (by
      linarith only [hl,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20)
        (show 20 ≤ a+1 by linarith) 3])
    have ham : a ≤ m := by
      by_contra! h
      linarith only [hu,hl,pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1)
        (show (m:ℝ)+1 ≤ a+1 by linarith) 3]
    have hw : GlueSize l ((m:ℝ)+5) := by
      have h := mul_le_mul_of_nonneg_right hm (sq_nonneg (m:ℝ))
      refine ⟨by linarith,Real.le_sqrt_of_sq_le ?_,?_⟩ <;> nlinarith
    refine ⟨⟨⟨l,m,X,k⟩,hx,hw,cube_glue hm hl'⟩,?_,?_⟩
    · change (J:ℝ) ≤ m
      linarith
    have hcost : 20000000000 ≤ (m:ℝ)*δ := by
      apply (div_le_iff₀ hd).mp
      unfold a at ham
      linarith [Nat.cast_nonneg (α := ℝ) J]
    have hh : 10000 * patchLoss l m ≤ δ*l := by
      linarith only [patch_loss_estimate hm hl' hu,
        mul_le_mul_of_nonneg_right hcost (sq_nonneg (m:ℝ)),mul_le_mul_of_nonneg_left hl' hd.le]
    change cellPartial B v.val l X k + 10000 * patchLoss l m ≤ (1+ε)*(l*P.c v.val)
    unfold δ at hk hh
    linarith only [hk,hh]
  choose p hd hp using step
  obtain ⟨L,hL⟩ := Set.finite_range (fun v => (p v).l) |>.bddAbove
  exact ⟨p,L,fun v => hL (Set.mem_range_self v),hd,hp⟩

namespace Layout
variable (D : Layout B P J ε)

def step (v : Face P) := (D.p v).l + 4*(D.p v).m

def mid (i : Slot P) := (i.2:ℝ) * D.step i.1

theorem large (v : Face P) : 100 ≤ (D.p v).l := (D.p v).size.large
theorem long (D : Layout B P J ε) : 100 ≤ D.L := by
  obtain ⟨v,hv⟩ := poly_nonempty P
  exact (D.large ⟨v,hv⟩).trans (D.bound _)

theorem positive (v : Face P) : 0 < D.step v := by
  unfold step
  linarith only [D.large v,(D.p v).size.mlo]

/-- The centre is strictly on the vacuum side. Thus every base site
in a collar remains present even when the snapped line is shifted. -/
structure Placement (D : Layout B P J ε) (T : ℝ) where
  z : Slot P → Pt
  lattice : ∀ i, Lattice B.b (z i)
  normal : ∀ i, T*P.c i.1.val+1 ≤ dot (z i) i.1.val ∧
    dot (z i) i.1.val ≤ T*P.c i.1.val+5
  tangent : ∀ i, D.mid i-2 ≤ cross i.1.val (z i) ∧ cross i.1.val (z i) ≤ D.mid i+2

theorem place_exists (hb : B.correct) (T : ℝ) : Nonempty (D.Placement T) := by
  choose z hz hn hn' ht ht' using fun i : Slot P =>
    lattice_near hb (P.normal _ i.1.property) (T*P.c i.1.val+3) (D.mid i)
  exact ⟨z,hz,fun i => ⟨by linarith [hn i],by linarith [hn' i]⟩,
    fun i => ⟨ht i,ht' i⟩⟩

end Layout
end PlanarLJ.Recovery
