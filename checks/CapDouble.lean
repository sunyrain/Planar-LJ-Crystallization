import CapBinding
import CapTouch
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {i j n : ℕ}

private theorem contact_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 2 ≤ i) (hj : 0 < j) : F (i+j) + 2 ≤ F i + F j ∧
      (4 ≤ i+j → F (i+j) + 2 < F i + F j) := by
  obtain ⟨X,hx,he⟩ := (hm i).1
  obtain ⟨Y,hy,he'⟩ := (hm j).1
  obtain ⟨r,hr,ha⟩ := positiveSixthRoot realField (alphaPositive B hb)
  obtain ⟨u,hu,v,hv,huv,hd⟩ := close_shifts hb (hm i) hi hx he
    (by rw [hy.2]; exact hj : 0 < Y.length) hr ha
  obtain ⟨p,a,b,ha',hb',hne,h₁,h₂,hall⟩ := two_contacts hr hu hv huv hd
  obtain ⟨h,hc,hstrict⟩ := contact_sum hr ha ha' hb' hne h₁ h₂ hall
  have had : admissible (i+j) (X ++ Y.map (plusP p)) :=
    ⟨List.nodup_append.mpr ⟨hx.1,plusNodup p hy.1,h⟩,
      by rw [List.length_append,List.length_map,hx.2,hy.2]⟩
  have hl := (hm _).2 _ had
  rw [appendEnergy,he,twoDimShift,he'] at hl
  refine ⟨by linarith only [hc,hl],?_⟩
  intro hn
  rw [hx.2,hy.2] at hstrict
  have hm' : 2 < i*j := by nlinarith [Nat.mul_le_mul hi hj]
  linarith only [hstrict hm',hl]

/-- Every nontrivial split except the two singletons has at least
two units of binding energy. -/
theorem double_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 0 < i) (hj : 0 < j) (hn : 3 ≤ i+j) :
    F (i+j) + 2 ≤ F i + F j := by
  by_cases h : 2 ≤ i
  · exact (contact_binding hb hm h hj).1
  rw [Nat.add_comm,add_comm (F i)]
  exact (contact_binding hb hm (by omega) hi).1

theorem strict_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 0 < i) (hj : 0 < j) (hn : 4 ≤ i+j) :
    F (i+j) + 2 < F i + F j := by
  by_cases h : 2 ≤ i
  · exact (contact_binding hb hm h hj).2 hn
  rw [Nat.add_comm,add_comm (F i)]
  exact (contact_binding hb hm (by omega) hi).2 (by omega)

theorem small_minima (hb : B.correct) (hm : ∀ k, minimum B k (F k)) :
    F 1 = 0 ∧ F 2 = -1 ∧ F 3 = -3 := by
  have hl (k : ℕ) : (k:ℝ) * (1-k) ≤ 2 * F k := by
    obtain ⟨Z,hz,he⟩ := (hm k).1
    simpa only [natR_real,hz.2,he] using finiteLower B Z
  have h₂ := unitBinding realField hb hm (by decide : 0 < 1) (by decide : 0 < 1)
  have h₃ := double_binding hb hm (by decide : 0 < 2) (by decide : 0 < 1) (by decide)
  have h₁ := minimumOne (hm 1)
  have l₂ := hl 2
  have l₃ := hl 3
  norm_num at l₂ l₃ h₂ h₃
  exact ⟨h₁,by linarith,by linarith⟩

theorem split_bound (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 3 ≤ n) {d : ℝ} (hs : leastSplit F n d) : 2 ≤ d := by
  obtain ⟨k,hk,hkn,rfl⟩ := hs.1
  have h := double_binding hb hm hk (by omega : 0 < n-k) (by omega)
  rw [show k+(n-k) = n by omega] at h
  linarith only [h]

theorem split_sharp (hb : B.correct) (hm : ∀ k, minimum B k (F k)) :
    leastSplit F 2 1 ∧ leastSplit F 3 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := small_minima hb hm
  constructor
  · exact ⟨⟨1,by decide,by decide,by norm_num [h₁,h₂]⟩,by
      intro i hi hj
      interval_cases i
      norm_num [h₁,h₂]⟩
  exact ⟨⟨1,by decide,by decide,by norm_num [h₁,h₂,h₃]⟩,by
    intro i hi hj
    interval_cases i <;> norm_num [h₁,h₂,h₃]⟩

theorem split_strict (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 4 ≤ n) {d : ℝ} (hs : leastSplit F n d) : 2 < d := by
  obtain ⟨k,hk,hkn,rfl⟩ := hs.1
  have h := strict_binding hb hm hk (by omega : 0 < n-k) (by omega)
  rw [show k+(n-k) = n by omega] at h
  linarith only [h]

end PlanarLJ.Cap
