import CapCuts
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ} {X : ℕ → Config ℝ}
  {u : Pt} {p : ℕ → Pt} {h : ℕ → ℕ}

/-- Only the occupation marginal, with no hypothesis on the orientation
field, exposed particles, tightness of defects, or convergence of energies. -/
def Occupation (B : Bulk ℝ) (S : Surface ℝ) (X : ℕ → Config ℝ)
    (h : ℕ → ℕ) (p : ℕ → Pt) (u : Pt) : Prop :=
  ∀ φ : Pt → ℝ, (∃ C, ∀ x, |φ x| ≤ C) → Continuous φ →
    Tendsto (fun j => vsum (X (h j)) (fun x => φ (relocate Real.sqrt (h j) (p j) x)) / (h j : ℝ))
      atTop (𝓝 ((∫ x in {x | crystal B Real.sqrt S.c S.A u x}, φ x) / B.b))

private theorem hit (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hc : InteriorBound S.c) (hu : unit u) (hw : Occupation B S X h p u)
    {d : ℝ} (hd : 0 < d) {y : Pt} (hy : crystal B Real.sqrt S.c S.A u y) :
    ∀ᶠ j in atTop, ∃ x ∈ X (h j), dist (relocate Real.sqrt (h j) (p j) x) y < d := by
  let φ := fun x : Pt => min 1 (max 0 (2 - dist x y / (d/2)))
  have hpos (x : Pt) : 0 ≤ φ x := le_min zero_le_one (le_max_left _ _)
  have hbd : ∃ C, ∀ x, |φ x| ≤ C :=
    ⟨1,fun x => by rw [abs_of_nonneg (hpos x)]; exact min_le_left _ _⟩
  have hcont : Continuous φ := by unfold φ; fun_prop
  obtain ⟨hK,hconv⟩ := crystal_body B S u
  have hl := weighted_limit hK hconv ((test_iff φ).mpr ⟨hbd,hcont⟩)
  obtain ⟨s,hs',H⟩ := uniformSquares realField (coreBody realField hb hs hc hu) hd
  obtain ⟨v,hv⟩ := H y hy
  have hI := squareCost realField hs' (v := v) hl (by
    intro x
    unfold weighted
    split
    · exact hpos x
    · exact le_rfl) (by
    intro x hx
    obtain ⟨h1,h2⟩ := hv x hx
    have ht : dist x y ≤ d/2 := by nlinarith [(distance_bounds x y).1]
    rw [weighted,if_pos h1]
    apply le_min le_rfl
    exact le_max_of_le_right (by linarith [(div_le_one (by positivity : 0 < d/2)).mpr ht]))
  have hp := div_pos (lt_of_lt_of_le (mul_pos hs' hs') hI) hb.1
  filter_upwards [(hw φ hbd hcont).eventually (lt_mem_nhds hp)] with j hj
  by_contra! hnone
  have eq : vsum (X (h j)) (fun x => φ (relocate Real.sqrt (h j) (p j) x)) = 0 := by
    rw [← sum_zero (X (h j))]
    apply vsumCongr
    intro x hx
    have ht := (le_div_iff₀ (by positivity : 0 < d/2)).mpr
      (show 2*(d/2) ≤ dist (relocate Real.sqrt (h j) (p j) x) y by linarith [hnone x hx])
    exact (min_eq_right (show max 0 (2 - dist (relocate Real.sqrt (h j) (p j) x) y /
      (d/2)) ≤ 1 by rw [max_eq_left (sub_nonpos.mpr ht)]; norm_num)).trans
        (max_eq_left (sub_nonpos.mpr ht))
  simp [eq] at hj

theorem inner (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hc : InteriorBound S.c) (hu : unit u) (hw : Occupation B S X h p u)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ y, crystal B Real.sqrt S.c S.A u y →
      ∃ x ∈ (X (h j)).map (relocate Real.sqrt (h j) (p j)), d2 x y < d*d := by
  have hd' : 0 < d/4 := by positivity
  obtain ⟨A,ha,hf,hcov⟩ := (crystal_body B S u).1.finite_cover_balls hd'
  have hall : ∀ᶠ j in atTop, ∀ y ∈ A, ∃ x ∈ X (h j),
      dist (relocate Real.sqrt (h j) (p j) x) y < d/4 :=
    (eventually_all_finite hf).mpr fun _ hy => hit hb hs hc hu hw hd' (ha hy)
  filter_upwards [hall] with j hj
  intro y hy
  obtain ⟨z,hz,hyz⟩ := Set.mem_iUnion₂.mp (hcov hy)
  obtain ⟨x,hx,hxz⟩ := hj z hz
  let w := relocate Real.sqrt (h j) (p j) x
  have hdist : dist w y < d/2 := by
    have hzy := Metric.mem_ball.mp hyz
    change dist w z < _ at hxz
    linarith only [dist_triangle_right w y z,hzy,hxz]
  exact ⟨w,List.mem_map_of_mem (f := relocate Real.sqrt (h j) (p j)) hx,
    by nlinarith [(distance_bounds w y).2,dist_nonneg (x := w) (y := y)]⟩

private theorem outside_mass (hc : InteriorBound S.c)
    (hw : Occupation B S X h p u) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∀ᶠ j in atTop, ∀ v b, unit v → (∀ y, crystal B Real.sqrt S.c S.A u y → dot y v ≤ b) →
      0 < (h j : ℝ) →
      weight (X (h j)) v (√(h j : ℝ) * (b+r+dot (p j) v)) ≤ (t * √(h j : ℝ))^2 := by
  let A := {x | crystal B Real.sqrt S.c S.A u x}
  let φ := fun x => min 1 (Metric.infDist x A / (r/2))
  have hpos (x : Pt) : 0 ≤ φ x :=
    le_min zero_le_one (div_nonneg Metric.infDist_nonneg (by positivity))
  have hbd : ∃ C, ∀ x, |φ x| ≤ C :=
    ⟨1,fun x => by rw [abs_of_nonneg (hpos x)]; exact min_le_left _ _⟩
  have hcont : Continuous φ :=
    continuous_const.min ((Metric.continuous_infDist_pt A).div_const _)
  have hi : (∫ x in A, φ x) = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0:ℝ)) (crystal_body B S u).1.measurableSet
      (by intro x hx; simp [φ,Metric.infDist_zero_of_mem (show x ∈ A from hx)])]
    simp
  have hw' := hw φ hbd hcont
  unfold A at hi
  rw [hi,zero_div] at hw'
  filter_upwards [hw'.eventually (gt_mem_nhds (sq_pos_of_pos ht))] with j hj
  intro v b hv hb hn
  rw [mul_pow, Real.sq_sqrt hn.le]
  apply le_trans _ ((div_lt_iff₀ hn).mp hj).le
  apply sumCompare
  intro x _
  split
  · rename_i htop
    let z := relocate Real.sqrt (h j) (p j) x
    have he := scaleProjection (root := Real.sqrt) (n := h j)
      (by rw [natR_real]; exact Real.sqrt_pos.mpr hn) (p j) v x
    rw [natR_real] at he
    have hproj : b+r < dot z v := by
      rw [← he] at htop
      exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_left htop (Real.sqrt_nonneg _))
    have hfar := supportDistance hr hv hb hproj
    have hdist : r/2 ≤ Metric.infDist z A := by
      apply (Metric.le_infDist (show A.Nonempty from ⟨origin,crystalZero hc⟩)).mpr
      intro y hy
      by_contra! h
      exact hfar ⟨y,hy,by nlinarith [(distance_bounds z y).2,dist_nonneg (x := z) (y := y)]⟩
    exact le_min le_rfl ((one_le_div (by positivity : 0 < r/2)).mpr hdist)
  · exact hpos _

/-- The same translations work for all the atoms. In particular no
exterior-defect estimate is needed to pass from weak to Hausdorff convergence. -/
theorem close_of_occupation (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : GroundSequence B F X) (hi : Increasing h)
    (hw : Occupation B S X h p u) (d : ℝ) (hd : 0 < d) :
    PlanarLJ.Extraction.Eventually (fun j =>
      closeSets ((X (h j)).map (relocate Real.sqrt (h j) (p j)))
        (crystal B Real.sqrt S.c S.A u) d) := by
  have hc := interior_direct hb K hs.1
  obtain ⟨r,hr,hsep⟩ := crystalBuffer realField hb hs hc hu hd
  have ht := div_pos hr (capC_pos hb)
  let t := r / capC B
  obtain ⟨L,hL⟩ := exists_nat_gt ((1/t)^2)
  apply eventually_atTop.mp
  filter_upwards [inner hb hs hc hu hw hd,inner hb hs hc hu hw hr,
    outside_mass hc hw hr ht,eventually_ge_atTop L] with j hj hj' hcut hjL
  have hnL : (L:ℝ) ≤ h j := by exact_mod_cast hjL.trans (grows hi j)
  have hn : 0 < (h j : ℝ) := lt_of_le_of_lt (sq_nonneg _) (hL.trans_le hnL)
  have hn' := Real.sqrt_pos.mpr hn
  have hroot : 0 < Real.sqrt (natR (h j)) := by rw [natR_real]; exact hn'
  have hrad : 1 ≤ t * √(h j : ℝ) := by
    rw [mul_comm,← div_le_iff₀ ht]
    exact (Real.le_sqrt (by positivity) hn.le).mpr (hL.le.trans hnL)
  refine ⟨?_,hj⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  by_contra hout
  obtain ⟨v,b,hv,hb',hfar⟩ := hsep _ hout
  obtain ⟨w,hw',hclose⟩ := hj' origin (crystalZero hc)
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hw'
  have hbase : dot x v ≤ √(h j : ℝ) * (b+r+dot (p j) v) := by
    have h₁ := (projections (frame hv) hr.le hclose.le).1.2
    have eq := scaleProjection hroot (p j) v x
    rw [natR_real] at eq
    rw [← eq]
    apply mul_le_mul_of_nonneg_left _ hn'.le
    linarith only [h₁,hb' origin (crystalZero hc)]
  have hcap := cap_bound hb K hm (hx (h j)).1 (hx (h j)).2 hv hx' hz
    hbase hrad (hcut v b hv hb' hn)
  have eq := scaleProjection hroot (p j) v z
  rw [natR_real] at eq
  have ht' : capC B * t = r := mul_div_cancel₀ r (capC_pos hb).ne'
  have hbad := mul_lt_mul_of_pos_left hfar hn'
  linarith only [hbad,hcap,eq,congrArg (fun y => y * √(h j : ℝ)) ht']

theorem hausdorff_of_occupation (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : GroundSequence B F X) (hi : Increasing h)
    (hw : Occupation B S X h p u) :
    Tendsto (fun j => hd ((X (h j)).map (relocate Real.sqrt (h j) (p j)))
      (crystal B Real.sqrt S.c S.A u)) atTop (𝓝 0) :=
  hd_limit (close_of_occupation hb K hm hs hu hx hi hw)

/-- Even the old sparse-vacuum predicate follows, with empty witnesses. -/
theorem vacuum_of_occupation (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : GroundSequence B F X) (hi : Increasing h)
    (hw : Occupation B S X h p u) :
    VacuumSparse Real.sqrt X h p (crystal B Real.sqrt S.c S.A u) := by
  intro r t hr ht
  obtain ⟨N,hN⟩ := close_of_occupation hb K hm hs hu hx hi hw r hr
  refine ⟨N,fun j hj => ⟨[],?_,?_⟩⟩
  · simp only [natR_real,List.length_nil,Nat.cast_zero]
    positivity
  intro x hx' _ hno
  exact (hno ((hN j hj).1 _ (List.mem_map_of_mem (f := relocate Real.sqrt (h j) (p j)) hx'))).elim

theorem synchronize (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hs : S.correct B Real.sqrt)
    (hx : GroundSequence B F X) (hj : joint B Real.sqrt S X) :
    synchronized B Real.sqrt S X := by
  intro f hf
  obtain ⟨g,p,u,hg,hu,hjoint⟩ := hj f hf
  exact ⟨g,p,u,hg,hu,hjoint,close_of_occupation hb K hm hs hu hx (increaseComp hf hg)
    ((joint_iff _ _ _ _ _ _).mp hjoint).1⟩

end PlanarLJ.Cap
