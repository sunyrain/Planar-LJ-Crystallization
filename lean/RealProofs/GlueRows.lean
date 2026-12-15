import GlueCover
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open Filter

theorem vsum_finset {X : Config ℝ} (h : X.Nodup) (f : Pt → ℝ) :
    vsum X f = ∑ x ∈ X.toFinset, f x := by
  induction X with
  | nil => simp [vsum]
  | cons x X ih =>
    obtain ⟨hn,hX⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn),← ih hX]
    rfl

theorem vsum_toList (X : Finset Pt) (f : Pt → ℝ) :
    vsum X.toList f = ∑ x ∈ X, f x := by
  rw [vsum_finset (Finset.nodup_toList _),Finset.toList_toFinset]

theorem trim_negative {X Y : Config ℝ} (h : X.Nodup) (h' : Y.Nodup)
    (hs : ∀ y ∈ Y, y ∈ X) {f : Pt → ℝ}
    (hf : ∀ x ∈ X, x ∉ Y → f x ≤ 0) : vsum X f ≤ vsum Y f := by
  have ht : Y.toFinset ⊆ X.toFinset := fun _ hy =>
    List.mem_toFinset.mpr (hs _ (List.mem_toFinset.mp hy))
  rw [vsum_finset h,vsum_finset h',← Finset.sum_sdiff ht]
  apply add_le_of_nonpos_left
  apply Finset.sum_nonpos
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
  exact hf _ (List.mem_toFinset.mp h1) (mt List.mem_toFinset.mpr h2)

theorem attract_unit {B : Bulk ℝ} (hb : B.correct) {x y : Pt} (hd : 1 ≤ d2 x y) :
    pair B x y ≤ 0 := by
  by_cases he : x = y
  · simp [pair,he]
  have h1 : 1 ≤ d2 x y ^ 3 := one_le_pow₀ hd
  have h2 := coeffPos hb x y
  have h3 : coeff B x y ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_right h1 h2,alphaTwo hb,coeffPoly B x y he]
  rw [pairCoeff]
  nlinarith

/-- Uniform lower bound on an arbitrary finite subrow of the full crystal. -/
theorem lattice_subrow {B : Bulk ℝ} (hb : B.correct) {x : Pt} (hx : Lattice B.b x)
    {Y : Config ℝ} (hn : Y.Nodup) (hY : ∀ y ∈ Y, Lattice B.b y) :
    2*eStar B ≤ vsum Y (pair B x) := by
  obtain ⟨j,hj⟩ := finiteCutoff (b:=B.b) (Y.map (fun y => csub y x)) (by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
    exact latticeToBox (latticeDiff (hY y hy) hx))
  rw [← bulkValue B hb]
  apply le_of_tendsto (((limit_iff.mp hb.2.2.2.2.2).const_mul (alpha B^2)).sub
    ((limit_iff.mp hb.2.2.2.2.1).const_mul (2*alpha B)))
  filter_upwards [eventually_ge_atTop j] with k hk
  change (alpha B)^2*Zsum B.b 6 k - 2*alpha B*Zsum B.b 3 k ≤ _
  rw [← translatedRow B x]
  apply nonposSubset _ _ _ hn
  · intro y hy
    refine List.mem_map.mpr ⟨csub y x,hj k hk _ (List.mem_map.mpr ⟨y,hy,rfl⟩),?_⟩
    ext <;> simp [plusP,csub]
  intro y hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  exact latticeAttract hb hx (latticePlus hx (boxLattice _ _ _ hw))

/-- Negative part of interactions beyond a variable cutoff. -/
theorem remote_row {B : Bulk ℝ} (hb : B.correct) {x : Pt} {m : ℕ} (hm : 0 < m)
    {Y : Config ℝ} (hs : Sep (1/2) Y) (hd : ∀ y ∈ Y, (m:ℝ)*m ≤ d2 x y) :
    -(10000/(m:ℝ)^4) ≤ vsum Y (pair B x) := by
  have ht := tailEstimate B hb x (by norm_num : (0:ℝ) < 1/2) m hm Y hs (by
    intro y hy
    rw [natR_real]
    nlinarith [hd y hy])
  rw [natR_real] at ht
  have hc := sumCompare Y (fun y => (-2) * coeff B x y) (pair B x) (by
    intro y _
    rw [pairCoeff]
    nlinarith [sq_nonneg (coeff B x y)])
  rw [sum_mul] at hc
  rw [← neg_div,div_le_iff₀ (by positivity : (0:ℝ) < m^4)]
  linarith only [mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ m^4),ht,alphaTwo hb]

open Classical in
def extSites (B : Bulk ℝ) (ν : Pt) (l : ℝ) (k : ℕ) :=
  (latticeBox B.b k).filter fun z => decide (outer ν l z)

theorem mem_extSites {B : Bulk ℝ} {ν z : Pt} {l : ℝ} {k : ℕ} :
    z ∈ extSites B ν l k ↔ z ∈ latticeBox B.b k ∧ outer ν l z := by
  simp [extSites]

theorem ext_row (B : Bulk ℝ) (ν : Pt) (l : ℝ) (x : Pt) (k : ℕ) :
    outsideSum B ν l x k = vsum (extSites B ν l k) (pair B x) := by
  classical
  unfold extSites
  rw [← sumFiltered]
  apply vsumCongr
  intro z _
  by_cases ho : outer ν l z
  · rw [if_pos ho,if_pos (show dot z ν < 0 ∧ ¬inSquare ν l z from ho)]
  rw [if_neg ho,if_neg (show ¬(dot z ν < 0 ∧ ¬inSquare ν l z) from ho)]

theorem ext_sep {B : Bulk ℝ} (hb : B.correct) (ν : Pt) (l : ℝ) (k : ℕ) :
    Sep (1/2) (extSites B ν l k) := by
  refine ⟨(latticeNodup hb.1 k).filter _,?_⟩
  intro x hx y hy hne
  linarith only [latticeSep hb.2.1 (boxLattice _ _ _ (mem_extSites.mp hx).1)
    (boxLattice _ _ _ (mem_extSites.mp hy).1) hne]

end PlanarLJ.RealCheck
