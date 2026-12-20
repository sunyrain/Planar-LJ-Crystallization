import RecCorners
import RecLayers
import RecHoles
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

variable {J : ℕ} {ε : ℝ} {D : Layout B P J ε}
namespace Layout.Placement
variable (A : D.Placement T) {i j : Slot P} {x y : Pt}

variable {S : Finset Pt} {I : Finset (Slot P)}

def endStrip (i : Slot P) (x : Pt) :=
  let m := ((D.p i.1).m:ℝ)
  let l := (D.p i.1).l
  let t := cross i.1.val (A.z i)
  |dot x i.1.val-T*P.c i.1.val| ≤ 3*m ∧
    (|cross i.1.val x-(t-l/2)| ≤ 3*m ∨ |cross i.1.val x-(t+l/2)| ≤ 3*m)

def junction (P : Poly) (T L : ℝ) (x : Pt) :=
  ∃ q ∈ P.F ×ˢ P.F, nearPair P T (6*L) q x

theorem shallow_cover (hs : Stock B P T S) (hI : A.Exact I)
    (hx : x ∈ A.keep I S) (hd : ¬inner P T J x) (hc : ¬junction P T D.L x) :
    ∃ i ∈ I, A.endStrip i x := by
  unfold inner at hd
  push_neg at hd
  obtain ⟨ν,hn,hd⟩ := hd
  let v : Face P := ⟨ν,hn⟩
  have hg := ((hs _).mp (A.kept.mp hx).1).2
  obtain ⟨k,hk,hk'⟩ := near_integer (cross ν x / D.step v)
  let i : Slot P := (v,k)
  have hs' : 0 < D.step v := D.positive v
  have ht : |cross ν x-cross ν (A.z i)| ≤ (D.p v).l/2 + 2*(D.p v).m + 2 := by
    have he : cross ν x / D.step v * D.step v = cross ν x := div_mul_cancel₀ _ hs'.ne'
    have h₁ := mul_le_mul_of_nonneg_right hk hs'.le
    have h₂ := mul_le_mul_of_nonneg_right hk' hs'.le
    have h₃ : (k:ℝ)*D.step v-2 ≤ cross ν (A.z i) ∧
      cross ν (A.z i) ≤ (k:ℝ)*D.step v+2 := A.tangent i
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃,he,
      show D.step v = (D.p v).l+4*(D.p v).m from rfl]
  have h₄ : T*P.c ν+1 ≤ dot (A.z i) ν ∧ dot (A.z i) ν ≤ T*P.c ν+5 := A.normal i
  have hm := (D.p v).size.mlo
  have hl : 4*((D.p v).m:ℝ)+20 ≤ (D.p v).l := by
    have hw := (D.p v).size.collar
    nlinarith only [Real.sq_sqrt (show 0 ≤ (D.p v).l by linarith [D.large v]),hm,
      pow_le_pow_left₀ (by positivity) hw 2,sq_nonneg ((D.p v).m:ℝ)]
  have hnorm : |dot x ν-dot (A.z i) ν| < (D.p v).l/2 := by
    rw [abs_lt]; constructor <;> linarith only [hd,hg ν hn,hl,D.deep v,h₄,D.large v]
  have hi : i ∈ I := by
    apply (hI i).mpr
    intro w hw hne
    have ho := same_frame (P.normal _ hn) (x := x) (y := A.z i) (a := D.L)
      (by linarith [D.long]) (by linarith [hnorm,D.bound v,D.long])
      (by linarith [ht,hl,D.bound v]) (P.normal _ hw)
    by_contra! h
    apply hc
    refine ⟨(ν,w),Finset.mem_product.mpr ⟨hn,hw⟩,hne,?_,?_⟩
    · rw [abs_le]; constructor <;> linarith only [hd,D.deep v,hl,D.bound v,D.long,hg ν hn]
    rw [abs_le]; constructor <;> linarith only [abs_le.mp ho,h,hg w hw,D.long]
  have hout := (A.kept.mp hx).2 _ hi
  have htan : cross ν x-cross ν (A.z i) < -(D.p v).l/2 ∨
      (D.p v).l/2 ≤ cross ν x-cross ν (A.z i) := by
    by_contra! h
    apply hout
    apply (A.coordinates i x).mpr
    change inInterval (D.p v).l (dot x ν-dot (A.z i) ν) ∧
      inInterval (D.p v).l (cross ν x-cross ν (A.z i))
    unfold inInterval
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [abs_lt.mp hnorm,h]
  refine ⟨i,hi,?_,?_⟩
  · change |dot x ν-T*P.c ν| ≤ 3*(D.p v).m
    rw [abs_le]; constructor <;> linarith only [hd,hg ν hn,hm,D.deep v]
  rcases htan with h|h
  · left
    change |cross ν x-(cross ν (A.z i)-(D.p v).l/2)| ≤ 3*(D.p v).m
    rw [abs_le]; constructor <;> linarith only [h,abs_le.mp ht,hm]
  right
  change |cross ν x-(cross ν (A.z i)+(D.p v).l/2)| ≤ 3*(D.p v).m
  rw [abs_le]; constructor <;> linarith only [h,abs_le.mp ht,hm]

def shortRect (ν : Pt) (n r t : ℝ) (x : Pt) :=
  |dot x ν-n| ≤ r ∧ |cross ν x-t| ≤ r

theorem ends_count (hb : B.correct) (hs : onGrid B S) (i : Slot P) :
    ((S.filter (A.endStrip i)).card:ℝ) ≤ 10368*((D.p i.1).m:ℝ)^2 := by
  let m : ℝ := (D.p i.1).m
  let ends : Bool → ℝ := fun b => cross i.1.val (A.z i) +
    (if b then (D.p i.1).l/2 else -((D.p i.1).l/2))
  let E := fun (b : Bool) => shortRect i.1.val (T*P.c i.1.val) (3*m) (ends b)
  let U := S.filter (A.endStrip i)
  apply (cover_card (I := Finset.univ) E (by
    intro x hx
    obtain ⟨hn,ht|ht⟩ := (Finset.mem_filter.mp hx).2
    · exact ⟨false,Finset.mem_univ _,hn,by simpa only [ends,Bool.false_eq_true,if_false,
        ← sub_eq_add_neg] using ht⟩
    · exact ⟨true,Finset.mem_univ _,hn,ht⟩)).trans
  have h (b : Bool) : ((U.filter (E b)).card:ℝ) ≤ 576*(3*m)^2 := by
    apply rectangle_count hb (fun x hx => hs _
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1) (P.normal _ i.1.property)
      (T*P.c i.1.val) (ends b) (by unfold m; linarith [(D.p i.1).size.mlo])
    exact fun _ hx => (Finset.mem_filter.mp hx).2
  apply (Finset.sum_le_sum (fun b _ => h b)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul]
  unfold m
  norm_num
  linarith

end Layout.Placement
end PlanarLJ.Recovery
