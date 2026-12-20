import PolyChoice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

open Set

theorem finite_by_weight {ι : Type} {U : Set ι} {r C : ℝ} (hr : 0 < r)
    (h : ∀ I : Finset ι, ↑I ⊆ U → (I.card:ℝ)*r ≤ C) : U.Finite := by
  by_contra hin
  obtain ⟨n,hn⟩ := exists_nat_gt (C/r)
  obtain ⟨I,hi,he⟩ := Set.Infinite.exists_subset_card_eq hin n
  exact (not_lt_of_ge (h I hi)) (by rw [he]; exact (div_lt_iff₀ hr).mp hn)

def tile (b : ℝ) (x : Pt) := Ico x.1 (x.1+1) ×ˢ Ico x.2 (x.2+b)

private theorem cover (hb : B.correct) (y : Pt) :
    ∃ x, Lattice B.b x ∧ y ∈ tile B.b x := by
  let j := ⌊y.2/B.b⌋
  let i := ⌊y.1-j/2⌋
  have h1 : (j:ℝ)*B.b ≤ y.2 := (le_div_iff₀ hb.1).mp (Int.floor_le _)
  have h2 : y.2 < ((j:ℝ)+1)*B.b := (div_lt_iff₀ hb.1).mp (Int.lt_floor_add_one _)
  refine ⟨_,⟨i,j,rfl⟩,?_⟩
  have h3 : (i:ℝ) ≤ y.1-j/2 := Int.floor_le _
  have h4 : y.1-j/2 < (i:ℝ)+1 := Int.lt_floor_add_one _
  simp only [tile,mem_prod,mem_Ico,latticePoint,intR_real]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem unique (hb : B.correct) {x y z : Pt} (hx : Lattice B.b x)
    (hy : Lattice B.b y) (h : z ∈ tile B.b x) (k : z ∈ tile B.b y) : x = y := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨p,q,rfl⟩ := hy
  simp only [tile,mem_prod,mem_Ico,latticePoint,intR_real] at h k
  have he : (j:ℝ) < (q:ℝ)+1 := by apply lt_of_mul_lt_mul_left _ hb.1.le; linarith
  have hf : (q:ℝ) < (j:ℝ)+1 := by apply lt_of_mul_lt_mul_left _ hb.1.le; linarith
  have : j < q+1 := by exact_mod_cast he
  have : q < j+1 := by exact_mod_cast hf
  obtain rfl : j = q := by omega
  have : i < p+1 := by exact_mod_cast (show (i:ℝ) < (p:ℝ)+1 by linarith)
  have : p < i+1 := by exact_mod_cast (show (p:ℝ) < (i:ℝ)+1 by linarith)
  rw [show i = p by omega]

private theorem close_tile (hb : B.correct) {x y ν : Pt}
    (h : y ∈ tile B.b x) (hu : unit ν) : |dot y ν-dot x ν| ≤ 2 := by
  have h1 : B.b ≤ 1 := by nlinarith [hb.2.1]
  obtain ⟨⟨h2,h3⟩,h4,h5⟩ := h
  rw [abs_sub_comm]
  refine (same_frame (x := x) (y := y) (ν := (1,0)) (by norm_num [unit,norm2,dot]) (by norm_num : (0:ℝ) ≤ 1)
    (by simp only [dot]; rw [abs_le]; constructor <;> linarith)
    (by simp only [cross]; rw [abs_le]; constructor <;> linarith) hu).trans
    (by norm_num)

def buffer (P : Poly) := 2/P.r
theorem buffer_pos (P : Poly) : 0 < buffer P := div_pos (by norm_num) P.hr

private theorem widen {ν : Pt} (h : ν ∈ P.F) : 2 ≤ buffer P * P.c ν := by
  have h1 := mul_le_mul_of_nonneg_left (P.price _ h).1 (buffer_pos P).le
  rwa [show buffer P * P.r = 2 from div_mul_cancel₀ _ P.hr.ne'] at h1

def grid (B : Bulk ℝ) (P : Poly) (T : ℝ) : Set Pt :=
  {x | Lattice B.b x ∧ x ∈ dilateP P T}

private theorem tile_union (hb : B.correct) {S : Finset Pt} (hs : ↑S ⊆ grid B P T) :
    volume.real (⋃ x ∈ S, tile B.b x) = (S.card:ℝ) * B.b := by
  have hd : (↑S : Set Pt).PairwiseDisjoint (tile B.b) := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro x hx y hy ⟨z,hz,hz'⟩
    exact unique hb (hs hx).1 (hs hy).1 hz hz'
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)
    (fun x _ => ((measure_mono (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)).trans_lt
       (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne)]
  have hv (x : Pt) : volume.real (tile B.b x) = B.b := by
    change ((volume.prod volume) (_ ×ˢ _)).toReal = _
    rw [Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
      Real.volume_real_Ico,Real.volume_real_Ico]
    simp [max_eq_left hb.1.le]
  simp [hv]

private theorem surround (hb : B.correct) {S : Finset Pt} (hs : ↑S ⊆ grid B P T) :
    (⋃ x ∈ S, tile B.b x) ⊆ dilateP P (T+buffer P) := by
  intro y hy ν hn
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hy
  linarith only [(abs_le.mp (close_tile hb h (P.normal _ hn))).2,
    (hs hx).2 ν hn,widen hn]

theorem grid_count (hb : B.correct) (P : Poly) (ht : buffer P < T) :
    ∃ S : Finset Pt, (∀ x, x ∈ S ↔ Lattice B.b x ∧ x ∈ dilateP P T) ∧
      |B.b*S.card-area P.g*T^2| ≤ (3*buffer P*area P.g)*T := by
  have h := buffer_pos P
  have hp : 0 < T + buffer P := by linarith
  have upper (I : Finset Pt) (hi : ↑I ⊆ grid B P T) :
      (I.card:ℝ) * B.b ≤ (T+buffer P)^2*area P.g := by
    rw [← tile_union hb hi,← dilate_area P hp]
    exact measureReal_mono (surround hb hi) (dilate_compact P hp).measure_lt_top.ne
  have hf := finite_by_weight hb.1 upper
  let S := hf.toFinset
  have eq : ↑S = grid B P T := hf.coe_toFinset
  have hs : ↑S ⊆ grid B P T := eq.le
  have lower : dilateP P (T-buffer P) ⊆ ⋃ x ∈ S, tile B.b x := by
    intro y hy
    obtain ⟨x,hx,hm⟩ := cover hb y
    apply mem_iUnion₂.mpr
    refine ⟨x,?_,hm⟩
    change x ∈ (↑S : Set Pt)
    rw [eq]
    refine ⟨hx,?_⟩
    intro ν hn
    linarith only [(abs_le.mp (close_tile hb hm (P.normal _ hn))).1,hy ν hn,widen hn]
  have hlo := measureReal_mono (μ := volume) lower ((measure_mono (surround hb hs)).trans_lt
    (dilate_compact P hp).measure_lt_top).ne
  rw [dilate_area P (sub_pos.mpr ht),tile_union hb hs] at hlo
  refine ⟨S,fun x => show x ∈ (↑S : Set Pt) ↔ x ∈ grid B P T by rw [eq],?_⟩
  have hv : 0 ≤ area P.g := measureReal_nonneg
  have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le h.le) hv
  rw [abs_le]
  constructor <;> linarith only [hx,hlo,upper S hs,mul_nonneg (sq_nonneg (buffer P)) hv]
end PlanarLJ.Recovery
