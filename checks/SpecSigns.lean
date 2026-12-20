import SpecBarrier
import SpecTaylor
import SpecRows
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {f : ℝ → ℝ} {u : ℝ}

theorem in_band {xs : List Band} {a b : ℕ} (h : bands a b xs = true)
    (hab : a < b) {s : ℝ} (hs : s ∈ Set.Icc (tick a) (tick b)) :
    ∃ i ∈ xs, valid i = true ∧ tick i.a < tick i.b ∧ s ∈ Set.Icc (tick i.a) (tick i.b) := by
  have mono : StrictMono tick := by
    intro x y hxy
    unfold tick
    exact div_lt_div_of_pos_right (by exact_mod_cast hxy) (by norm_num)
  obtain ⟨i,hi,he,hl,hs'⟩ := hit h (mono hab) hs
  exact ⟨i,hi,he,mono hl,hs'⟩

theorem in_rows {xs : List Band} {a b : ℕ} (h : bands a b xs = true)
    (hab : a < b) {s : ℝ} (hs : s ∈ Set.Icc (tick a) (tick b)) :
    ∃ i ∈ xs, ∃ r ∈ i.rows, 0 < r.lower ∧ s ∈ Set.Icc r.lo r.hi := by
  obtain ⟨i,hi,hv,hl,hs'⟩ := in_band h hab hs
  exact ⟨i,hi,row_hit hv hl hs'⟩

def Twice (f : ℝ → ℝ) (s : ℝ) : Prop :=
  HasDerivAt f (deriv f s) s ∧ HasDerivAt (deriv f) (deriv (deriv f) s) s

def Contacts (f : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ n, Node n → l ≤ n → f n = 0 ∧ HasDerivAt f 0 n

def markedBands (xs : List Band) (l : ℕ) : Prop :=
  ∀ i ∈ xs, i.node = 0 ∨ (l ≤ i.node ∧ (i.node:ℤ) % 36 ∈ residues)

theorem marked_dual : markedBands dualRows 1 := by unfold markedBands; decide +kernel
theorem marked_direct : markedBands directRows 2 := by unfold markedBands; decide +kernel

/-- At a curvature contact the function and first derivative are supplied
only at the node. The segment to it may pass through many terminal rows. -/
def Profile (f : ℝ → ℝ) (u : ℝ) (xs : List Band) : Prop :=
  ∀ i ∈ xs, if i.node = 0 then ∀ r ∈ i.rows, Taylor f r (u*r.lower)
  else (∀ s ∈ Set.Icc (tick i.a) (tick i.b), Twice f s) ∧
    ∀ r ∈ i.rows, Taylor (deriv (deriv f)) r (u*r.lower)

theorem profile_sign {a b : ℕ} {xs : List Band} (hc : bands a b xs = true)
    (hab : a < b) {l : ℕ} (hm : markedBands xs l) (hz : Contacts f l)
    (hu : 0 < u) (hp : Profile f u xs)
    {s : ℝ} (hs : s ∈ Set.Icc (tick a) (tick b)) : 0 ≤ f s := by
  obtain ⟨i,hi,hv,hl,hs'⟩ := in_band hc hab hs
  specialize hp i hi
  split at hp
  · obtain ⟨r,hr,hp',h⟩ := row_hit hv hl hs'
    exact (mul_pos hu hp').le.trans (taylor_lower (hp r hr) h)
  · rename_i hn
    obtain ⟨he,hc'⟩ := (hm i hi).resolve_left hn
    have ht' : Node i.node := ⟨i.node,by norm_num,hc'⟩
    obtain ⟨hv',hd⟩ := hz _ ht' (by exact_mod_cast he)
    have hsub := Set.uIcc_subset_Icc (anchor_mem hv hn) hs'
    have hb : Bend f (deriv f) i.node s 0 := by
      refine ⟨hv',hd.deriv,fun t ht => (hp.1 t (hsub ht)).1,?_⟩
      intro t ht
      obtain ⟨r,hr,hp',h⟩ := row_hit hv hl (hsub ht)
      refine ⟨_,(hp.1 t (hsub ht)).2,?_⟩
      rw [mul_zero]
      exact (mul_pos hu hp').le.trans (taylor_lower (hp.2 r hr) h)
    simpa only [zero_mul] using bend_lower hb

def residuePart (f : ℝ → ℝ) (u : ℝ) (s : ℝ) := f s - u*0.0014365*principal s

/-- Only a lower curvature envelope is needed for the remainder. -/
def TailTest (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ t, 29/2 ≤ t → Twice (residuePart f u) t ∧
    -(2*u)*(if t < 23 then 0.00115 else 0.0000058) ≤ deriv (deriv (residuePart f u)) t

/-- The periodic barrier exceeds the adverse curvature allowance by
a strictly positive coefficient on each ray. -/
theorem quantitative_tail {l : ℝ} (hu : 0 < u) (h : TailTest f u)
    (hz : Contacts f l) (hl : l ≤ 29/2)
    {s : ℝ} (hs : 29/2 ≤ s) :
    ∃ n, Node n ∧ u*(if s < 23 then 0.00055 else 0.0000122)*(s-n)^2 ≤ f s := by
  obtain ⟨n,hn,h₁,h₂⟩ := periodic_barrier hs
  have hn' : 29/2 ≤ n := by split at h₁ <;> linarith
  obtain ⟨h0,hd⟩ := hz n hn (hl.trans hn')
  obtain ⟨hp,hp'⟩ := principal_node hn
  let g := residuePart f u
  have hb : Bend g (deriv g) n s (-u*(if s < 23 then 0.00115 else 0.0000058)) := by
    have hsub (t) (ht : t ∈ Set.uIcc n s) : 29/2 ≤ t :=
      le_trans (le_min hn' hs) ht.1
    refine ⟨by simp [g,residuePart,h0,hp],?_,fun t ht => (h _ (hsub _ ht)).1.1,?_⟩
    · simpa only [mul_zero,sub_zero] using (hd.sub (hp'.const_mul (u*0.0014365))).deriv
    · intro t ht
      obtain ⟨ht₁,ht₂⟩ := h _ (hsub _ ht)
      refine ⟨_,ht₁.2,?_⟩
      by_cases h' : s < 23
      · rw [if_pos h']
        split at ht₂ <;> linarith only [hu,ht₂]
      · rw [if_neg h'] at h₁ ⊢
        have ht' : 23 ≤ t := le_trans (le_min h₁ (le_of_not_gt h')) ht.1
        rw [if_neg (not_lt_of_ge ht')] at ht₂
        linarith only [ht₂]
  have ha := bend_lower hb
  unfold g residuePart at ha
  have hm := mul_le_mul_of_nonneg_left h₂ hu.le
  unfold barrier at hm
  refine ⟨n,hn,?_⟩
  split_ifs at hm ha ⊢ <;> linarith only [ha,hm]

theorem tail_sign {l : ℝ} (hu : 0 < u) (h : TailTest f u)
    (hz : Contacts f l) (hl : l ≤ 29/2)
    {s : ℝ} (hs : 29/2 ≤ s) : 0 ≤ f s := by
  obtain ⟨_,_,he⟩ := quantitative_tail hu h hz hl hs
  exact le_trans (by split <;> positivity) he

/-- The Laplace term need not be twice differentiable at zero. -/
def Start (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ s ∈ Set.Ioo (0:ℝ) (1/1000), ∃ v, HasDerivAt f v s ∧ 0.58*u ≤ v

theorem start_sign (hu : 0 < u) (hc : ContinuousOn f (Set.Icc 0 (1/1000)))
    (hf : Start f u) (h : f 0 = 0)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/1000) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Icc 0 (1/1000)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,hd,_⟩ := hf x hx
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,hd,hv⟩ := hf x hx
      rw [hd.deriv]
      linarith
  exact h ▸ hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hs,hs'⟩ hs

end PlanarLJ.Spectral
