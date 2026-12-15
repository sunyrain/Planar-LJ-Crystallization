import JointLebesgue
import Mathlib.Topology.MetricSpace.HausdorffDistance

open MeasureTheory Filter Topology Set PlanarLJ.Model PlanarLJ.Analysis
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- Euclidean Hausdorff distance via the complex plane, not the product max metric. -/
def hd (Y : Config ℝ) (K : Pt → Prop) : ℝ :=
  Metric.hausdorffDist (asComplex '' {x | x ∈ Y}) (asComplex '' {x | K x})

theorem hd_le {Y : Config ℝ} {K : Pt → Prop} {d : ℝ} (hd' : 0 < d)
    (h : closeSets Y K d) : hd Y K ≤ d := by
  have e {x y : Pt} (hxy : d2 x y < d * d) : dist (asComplex x) (asComplex y) ≤ d := by
    rw [dist_eq_norm, complex_dist, Real.sqrt_le_iff, pow_two]
    exact ⟨hd'.le,hxy.le⟩
  apply Metric.hausdorffDist_le_of_mem_dist hd'.le
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h.1 x hx
    exact ⟨_,mem_image_of_mem _ hy,e he⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h.2 x hx
    exact ⟨_,mem_image_of_mem _ hy,(dist_comm _ _).trans_le (e he)⟩

theorem hd_limit {Y : ℕ → Config ℝ} {K : Pt → Prop}
    (h : ∀ d : ℝ, 0 < d → Extraction.Eventually (fun j => closeSets (Y j) K d)) :
    Tendsto (fun j => hd (Y j) K) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_atTop.mpr (h (ε/2) (by positivity))] with j hj
  have hh : 0 ≤ hd (Y j) K := Metric.hausdorffDist_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hh]
  exact (hd_le (by positivity) hj).trans_lt (by linarith)

def RealConclusions (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ) : Prop :=
  S.A = volume.real {x | wulff S.c x} ∧
  Tendsto (fun n : ℕ => (F n - (n:ℝ) * eStar B) / Real.sqrt n)
    atTop (𝓝 (2 * Real.sqrt (S.A * B.b))) ∧
  ∀ X, GroundSequence B F X →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ p u, unit u ∧
      hd ((X n).map (relocate Real.sqrt n p)) (crystal B Real.sqrt S.c S.A u) < ε) ∧
    (∀ f : ℕ → ℕ, StrictMono f →
      ∃ (g : ℕ → ℕ) (p : ℕ → Pt) (u : Pt), StrictMono g ∧ unit u ∧
        JointLebesgue B S X (fun j => f (g j)) p u ∧
        Tendsto (fun j => hd ((X (f (g j))).map (relocate Real.sqrt (f (g j)) (p j)))
          (crystal B Real.sqrt S.c S.A u)) atTop (𝓝 0))

theorem interpret {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ} (hs : S.correct B Real.sqrt)
    (he : expansion B Real.sqrt S F)
    (hx : ∀ X, GroundSequence B F X →
      shape B Real.sqrt S X ∧ synchronized B Real.sqrt S X) :
    RealConclusions B S F := by
  refine ⟨area_is_volume hs, ?_,fun X hX => ?_⟩
  · unfold expansion at he
    simpa only [natR_real] using limit_iff.mp he
  obtain ⟨h1,h2⟩ := hx X hX
  constructor
  · intro ε hε
    filter_upwards [eventually_atTop.mpr (h1 (ε/2) (by positivity))] with n hn
    obtain ⟨p,u,hu,hclose⟩ := hn
    exact ⟨p,u,hu,(hd_le (by positivity) hclose).trans_lt (by linarith)⟩
  · intro f hf
    obtain ⟨g,p,u,hg,hu,hj,hh⟩ := h2 f (fun n => hf (Nat.lt_succ_self n))
    exact ⟨g,p,u,strictMono_nat_of_lt_succ hg, hu, (joint_iff _ _ _ _ _ _).mp hj, hd_limit hh⟩

def RealTarget : Prop :=
  ∃ (B : Bulk ℝ) (S : Surface ℝ) (F : ℕ → ℝ), B.correct ∧ S.correct B Real.sqrt ∧
    (∀ n, minimum B n (F n)) ∧ RealConclusions B S F

theorem of_paper_target (h : AbstractPaperTarget) : RealTarget := by
  obtain ⟨B,S,F,hB,hs,hm,he,hx⟩ := h ℝ Real.sqrt realField
  exact ⟨B,S,F,hB,hs,hm,interpret hs he hx⟩

/-- A direct route over the real numbers only. The five inputs remain explicit. -/
theorem real_selection
    (pack : Packing11 ℝ)
    (kernel : ∀ B : Bulk ℝ, B.correct → Nonempty (Comparison B Real.sqrt))
    (rect : ∀ B : Bulk ℝ, B.correct → sharpBulk B →
      ∀ c, CellLaw B Real.sqrt c → RectangleComparison c)
    (poly : ∀ B : Bulk ℝ, B.correct → sharpBulk B →
      ∀ S : Surface ℝ, S.correct B Real.sqrt → PolygonTests18 B S.c)
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) :
    RealTarget := by
  obtain ⟨B,hB⟩ := bulkExists realField
  obtain ⟨F,hm⟩ := minimumSequence realField hB
  obtain ⟨k⟩ := kernel B hB
  have hbulk := finiteSharp realField hB pack k
  obtain ⟨c,hc⟩ := cellLawExists realField hB hbulk
  have hi := interiorFromRectangles realField hB hc (rect B hB hbulk c hc)
  obtain ⟨A,hS⟩ := surfaceCorrect realField hc hi
  have hu := underfilledFrom18 realField hB hS (poly B hB hbulk _ hS)
  obtain ⟨he,hx⟩ := concludeAbstractTarget realField hB hS hm hbulk hi hu (profiles B hB hbulk F hm _ hS)
  exact ⟨B,⟨c,A⟩,F,hB,hS,hm,interpret hS he hx⟩

end PlanarLJ.RealCheck
