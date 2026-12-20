import CapBonusScalar
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X Y : Config ℝ} {i j n : ℕ}

private theorem site_cost (hm : ∀ k, minimum B k (F k)) (hx : admissible n X)
    (he : energy B X = F n) {x : Pt} (hp : x ∈ X) :
    vsum X (pair B x) ≤ F n - F (n-1) := by
  obtain ⟨Y,hY⟩ := permSite hp
  have hy : admissible (n-1) Y := by
    have hy := permLen hY
    rw [hx.2] at hy
    exact ⟨(List.nodup_cons.mp (hY.nodup hx.1)).2,by omega⟩
  linarith only [he,deleteSite B hY,(hm _).2 Y hy]

private theorem one_star (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) (hn : 2 ≤ n)
    {x : Pt} (hp : x ∈ X) : vsum X (pair B x) ≤ -1 := by
  have ht := unitBinding realField hb hm (by omega : 0 < n-1) (by decide : 0 < 1)
  rw [show n-1+1 = n by omega,minimumOne (hm 1)] at ht
  linarith only [site_cost hm hx he hp,ht]

private theorem glue_stars (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 2 ≤ i) (hj : 0 < j) (hn : 4 ≤ i+j) :
    F (i+j) + (2+127/4608) < F i + F j := by
  obtain ⟨X,hx,he⟩ := (hm i).1
  obtain ⟨Y,hy,he'⟩ := (hm j).1
  have hs (x : Pt) (ha : x ∈ X) (y : Pt) (hb' : y ∈ Y) :
      vsum X (pair B x) + vsum Y (pair B y) ≤ -2 := by
    by_cases h : 2 ≤ j
    · linarith only [one_star hb hm hx he hi ha,one_star hb hm hy he' h hb']
    linarith only [site_binding hb hm hx he (by omega) ha,siteNonpos B hb (hm j) hy he' y hb']
  obtain ⟨r,hr,ha⟩ := positiveSixthRoot realField (alphaPositive B hb)
  obtain ⟨u,hu,v,hv,huv,hd⟩ := close_shifts hb (hm i) hi hx he
    (by rw [hy.2]; exact hj : 0 < Y.length) hr ha
  obtain ⟨p,a,b,ha',hb',hne,h₁,h₂,hall⟩ := two_contacts hr hu hv huv hd
  have hc : 2 < X.length * Y.length := by
    rw [hx.2,hy.2]
    nlinarith [Nat.mul_le_mul hi hj]
  obtain ⟨h,hstrict⟩ := star_contact hr ha ha' hb' hne h₁ h₂ hall hc hs
  have had : admissible (i+j) (X ++ Y.map (plusP p)) :=
    ⟨List.nodup_append.mpr ⟨hx.1,plusNodup p hy.1,h⟩,
      by rw [List.length_append,List.length_map,hx.2,hy.2]⟩
  have hl := (hm _).2 _ had
  rw [appendEnergy,he,twoDimShift,he'] at hl
  linarith only [hstrict,hl]

/-- The third and subsequent cross interactions give a fixed gain
over the two-contact bound, uniformly in both fragment sizes. -/
theorem star_binding_strict (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 0 < i) (hj : 0 < j) (hn : 4 ≤ i+j) :
    F (i+j) + (2+127/4608) < F i + F j := by
  by_cases h : 2 ≤ i
  · exact glue_stars hb hm h hj hn
  rw [Nat.add_comm,add_comm (F i)]
  exact glue_stars hb hm (by omega) hi (by omega)

theorem star_binding (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hi : 0 < i) (hj : 0 < j) (hn : 4 ≤ i+j) :
    F (i+j) + (2+127/4608) ≤ F i + F j :=
  (star_binding_strict hb hm hi hj hn).le

theorem star_split_strict (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 4 ≤ n) {d : ℝ} (hs : leastSplit F n d) : 2+127/4608 < d := by
  obtain ⟨k,hk,hkn,rfl⟩ := hs.1
  have h := star_binding_strict hb hm hk (by omega : 0 < n-k) (by omega)
  rw [show k+(n-k) = n by omega] at h
  linarith only [h]

theorem star_split (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hn : 4 ≤ n) {d : ℝ} (hs : leastSplit F n d) : 2+127/4608 ≤ d :=
  (star_split_strict hb hm hn hs).le

theorem star_site (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) (hn : 4 ≤ n)
    {x : Pt} (hp : x ∈ X) : vsum X (pair B x) < -(2+127/4608) := by
  have ht := star_binding_strict hb hm (by omega : 0 < n-1) (by decide : 0 < 1) (by omega)
  rw [show n-1+1 = n by omega,minimumOne (hm 1)] at ht
  linarith only [site_cost hm hx he hp,ht]

/-- No deletion stability is needed to exclude a closest pair at
distance 0.84 in the original fixed-cardinality ground state. -/
theorem star_separation (hb : B.correct) (hm : ∀ k, minimum B k (F k))
    (hx : admissible n X) (he : energy B X = F n) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (84/100:ℝ)^2 < d2 x y := by
  intro x hxx y hyy hne
  obtain ⟨s,_,hsep,a,ha,b,hb',hab,he'⟩ := closest realField hx.1 hxx hyy hne
  by_contra! hn
  have hv := parameter_at_distance hb hab (by norm_num : (0:ℝ) ≤ 30199/10000)
    (s:=84/100) (by norm_num) (by linarith [hsep.2 x hxx y hyy hne])
  by_cases h : 4 ≤ n
  · have hlo := interaction_floor hsep ha hb' hab he' (by norm_num) hv
    rw [forceBalance (hm n) hx he ha _] at hlo
    linarith only [hlo,star_site hb hm hx he h ha]
  have hl := memberUpper X (pair B a) (-1) (fun z _ => pairLower B a z) b hb'
  rw [natR_real,hx.2,pairCoeff] at hl
  have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast (by omega : n ≤ 3)
  linarith only [hl,hv,sq_nonneg (coeff B a b - 3),hn',siteNonpos B hb (hm n) hx he a ha]

end PlanarLJ.Cap
