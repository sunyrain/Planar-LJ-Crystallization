import CapWindowMatch
import CapFanAngle
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

open scoped Smooth
open Classical Real
variable {X : Config ℝ} {Y : Layer} {a b c u : Pt} {δ : ℝ}

/-- Excluding the finitely many lines through two sites is enough to
work throughout with open triangle interiors. -/
def OffLines (X : Config ℝ) (u : Pt) :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → turn a b u ≠ 0

private theorem off_line (Y : Layer) (h : a ≠ b) :
    ∀ᵐ x, turn a b (preimageY Y x) ≠ 0 := by
  let A : AffineSubspace ℝ Pt := ⟨{x | turn a b (preimageY Y x) = 0},by
    intro r p q z hp hq hz
    change turn a b (preimageY Y (r • (p-q) + z)) = 0
    have he : turn a b (preimageY Y (r • (p-q) + z)) =
        r * (turn a b (preimageY Y p) - turn a b (preimageY Y q)) +
          turn a b (preimageY Y z) := by
      simp [turn,cross,csub,preimageY,scale,plusP]
      ring
    rw [he,hp,hq,hz,sub_zero,mul_zero,add_zero]⟩
  have hn : A ≠ ⊤ := by
    intro hn'
    let z : Pt := (a.1-(b.2-a.2),a.2+(b.1-a.1))
    have hx : Y.point z ∈ A := hn'.symm ▸ AffineSubspace.mem_top ℝ Pt _
    change turn a b (preimageY Y (Y.point z)) = 0 at hx
    rw [point_preimage,show turn a b z = d2 a b by
      simp only [z,turn,cross,csub,d2,norm2,dot]; ring] at hx
    exact (squarePos a b h).ne' hx
  rw [ae_iff]
  simpa only [ne_eq,not_not] using Measure.addHaar_affineSubspace volume A hn

theorem off_lines (Y : Layer) : ∀ᵐ x, OffLines Y.X (preimageY Y x) := by
  unfold OffLines
  apply (eventually_all_finite Y.X.finite_toSet).mpr
  intro a _
  apply (eventually_all_finite Y.X.finite_toSet).mpr
  intro b _
  by_cases h : a = b
  · exact Eventually.of_forall fun _ h' => (h' h).elim
  exact (off_line Y h).mono fun _ hh _ => hh

private theorem swept (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u)
    (ht : leftOf a b c) (hm : Fan.reading a u c ≤ Fan.reading a u b) :
    π < Fan.reading a u b ∧ Fan.reading a u c < π := by
  have hi : 0 < (Fan.quotient a b c).im := by
    rw [Fan.quotient_im]
    exact div_pos ht (Complex.normSq_pos.mpr (Fan.ray_ne hab))
  have hv : 0 < Fan.reading a b c ∧ Fan.reading a b c < π := by
    have h₀ := Complex.arg_nonneg_iff.mpr hi.le
    simp only [Fan.reading,if_pos h₀]
    exact ⟨h₀.lt_of_ne fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h.symm).2,
      Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩
  have hh : ((Fan.reading a u b + Fan.reading a b c - Fan.reading a u c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_add,Fan.reading_angle hau hab,
      Fan.reading_angle hab hac,Fan.reading_angle hau hac]
    abel
  obtain ⟨n,hn⟩ := Real.Angle.coe_eq_zero_iff.mp hh
  rw [zsmul_eq_mul] at hn
  have hn' : 0 < (n:ℝ) :=
    pos_of_mul_pos_left (by rw [hn]; linarith only [hm,hv.1]) (by positivity : 0 ≤ 2*π)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
    have : 0 < n := by exact_mod_cast hn'
    omega)
  have h₂ := mul_le_mul_of_nonneg_right h₁ pi_pos.le
  constructor <;> linarith only [hn,h₂,hv.2,(Fan.reading_bound a u b).2,
    (Fan.reading_bound a u c).1]

private theorem sector (ha : a ∈ X) (hs : Star X δ a) (hu : OffLines X u) :
    ∃ b c, GoodTriple X a b c ∧ leftOf a b u ∧ leftOf a u c := by
  let S := X.toFinset.filter (bond a)
  obtain ⟨d,hd,had⟩ := hs.start
  have hS : S.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd,had⟩⟩
  obtain ⟨b,hb,hm⟩ := S.exists_max_image (Fan.reading a u) hS
  obtain ⟨hb',hab⟩ := Finset.mem_filter.mp hb
  obtain ⟨c,hg,_⟩ := hs.extend b (List.mem_toFinset.mp hb') hab
  have hca := hg.2.2.2.2.2.2
  have hac : bond a c := by rw [bond,distSymm]; exact hca
  have hc := hg.2.2.1
  have ht := hg.2.2.2.1
  have hn := (leftNeq (leftCyc (leftCyc ht))).symm
  have hz := hu a ha c hc hn
  have hau : a ≠ u := by
    intro he
    exact hz (by rw [← he]; simp [turn,cross,csub])
  obtain ⟨h₁,h₂⟩ := swept (leftNeq ht) hn hau ht
    (hm c (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc,hac⟩))
  refine ⟨b,c,hg,?_,?_⟩
  · by_contra h
    exact h₁.not_ge (Fan.reading_small hau h)
  by_contra h
  exact h₂.not_ge (Fan.reading_large hau hn h fun he _ => hz (by rw [Fan.turn_rev,he,neg_zero]))

/-- A point closer to a than to b or c lies strictly before the
opposite edge of a near-equilateral triangle in its forward cone. -/
private theorem opposite (hg : GoodTriple X a b c)
    (h₁ : leftOf a b u) (h₂ : leftOf a u c)
    (hb : d2 a u ≤ d2 b u) (hc : d2 a u ≤ d2 c u) : leftOf b c u := by
  have ht : 0 < turn a b c := hg.2.2.2.1
  change 0 < turn a b u at h₁
  change 0 < turn a u c at h₂
  have he : turn a b c * (sideTest b u a + sideTest c u a) =
      turn a u c * (d2 b a + sideTest b c a) + turn a b u * (d2 c a + sideTest b c a) := by
    simp only [turn,cross,csub,sideTest,d2,norm2,dot]
    ring
  have hq : turn b c u = turn a b c - turn a u c - turn a b u := by
    simp only [turn,cross,csub]; ring
  obtain ⟨hab,hbc,hca⟩ := hg.2.2.2.2
  rw [distSymm a u] at hb hc
  have h₃ := sideFormula b u a
  have h₄ := sideFormula c u a
  have h₅ : d2 b a ∈ Set.Icc (0.96:ℝ) 1.05 := by
    rw [distSymm b a]; constructor <;> linarith only [hab.1,hab.2]
  have h₆ : 0.4 ≤ sideTest b c a := by
    linarith only [sideFormula b c a,h₅.1,hca.1,hbc.2]
  have hd : sideTest b u a + sideTest c u a ≤ 1.05 := by
    linarith only [h₃,h₄,h₅.2,hca.2,hb,hc]
  have he₁ : 1.2 ≤ d2 b a + sideTest b c a := by linarith only [h₅.1,h₆]
  have he₂ : 1.2 ≤ d2 c a + sideTest b c a := by linarith only [hca.1,h₆]
  change 0 < turn b c u
  linarith only [hq,he,ht,mul_le_mul_of_nonneg_left hd ht.le,
    mul_le_mul_of_nonneg_left he₁ h₂.le,mul_le_mul_of_nonneg_left he₂ h₁.le]

/-- The vacuum argument needs one nearest site, not a global
connectedness or covering theorem for the triangulation. -/
theorem covered {m : ℕ} (hr : Regular X (tolerance m) (radius m) u) (hu : OffLines X u)
    (hb : b ∈ X) (hd : d2 b u ≤ (8*pitch m)^2) :
    ∃ a b c, GoodTriple X a b c ∧ OpenTri a b c u := by
  obtain ⟨a,ha,hmin⟩ := X.toFinset.exists_min_image (fun t => d2 t u)
    ⟨b,List.mem_toFinset.mpr hb⟩
  have hnear (y) (hy : y ∈ X) := hmin y (List.mem_toFinset.mpr hy)
  have ha' := List.mem_toFinset.mp ha
  have hε : 0 ≤ 8*pitch m := mul_nonneg (by norm_num) (pitch_pos m).le
  have hh := hr.at_site ha' ((len_le hε ((hnear b hb).trans hd)).trans
    (by linarith only [radius_bound m]))
  obtain ⟨v,w,hg,h₁,h₂⟩ := sector ha' hh hu
  exact ⟨a,v,w,hg,h₁,opposite hg h₁ h₂ (hnear v hg.2.1) (hnear w hg.2.2.1),
    leftCyc (leftCyc h₂)⟩

end PlanarLJ.Cap.Window
