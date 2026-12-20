import CapWindowRoots
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Window
open Push Rim
open scoped ComplexConjugate

variable {X : Config ℝ} {B : Bulk ℝ} {a b e u : Pt} {δ ρ L : ℝ}

theorem Regular.at_site (hr : Regular X δ L u) (ha : a ∈ X) (hd : len a u ≤ L) :
    Star X δ a := by
  apply hr a ha
  rw [← len_sq]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2

private theorem spin_many (hb : B.correct) (he : unit e) (hd : 0 ≤ δ) (hs : Star X δ a)
    (hm : b ∈ X) (h : bond a b) (i : ℕ) (hi : ‖dir e a b - root6 B^i‖ ≤ ρ)
    (k : ℕ) :
    ∃ c ∈ X, bond a c ∧ ‖dir e a c - root6 B^(i+k)‖ ≤ ρ + 3*(k:ℝ)*δ := by
  induction k with
  | zero => exact ⟨b,hm,h,by simpa using hi⟩
  | succ k ih =>
    obtain ⟨c,hc,hac,hr⟩ := ih
    obtain ⟨d,hg,hq⟩ := hs.extend c hc hac
    have hv := spin_bound hb he hg hd hq
    refine ⟨d,hg.2.2.1,by rw [bond,distSymm]; exact hg.2.2.2.2.2.2,?_⟩
    rw [← add_assoc,pow_succ',Nat.cast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (root6 B*dir e a c) _).trans
    rw [← mul_sub,norm_mul,root6_norm hb,one_mul]
    linarith only [hv,hr]

private theorem root6_mod (hb : B.correct) (i : ℕ) : root6 B^(i%6) = root6 B^i := by
  conv_rhs => rw [← Nat.mod_add_div i 6,pow_add,pow_mul,root6_pow hb,one_pow,mul_one]

/-- Take at most five positive turns to find the required lattice
direction. The reverse of the resulting edge serves as the next
reference ray. No globally consistent labelling of edges is used. -/
theorem Ready.advance (hb : B.correct) (he : unit e) (hd : 0 ≤ δ) (hs : Star X δ a)
    (ha : a ∈ X) (hr : Ready X B e a ρ) (k : ℕ) (hk : k ≤ 4) :
    ∃ c ∈ X, bond a c ∧ ‖dir e a c - root6 B^k‖ ≤ ρ + 15*δ ∧
      Ready X B e c (ρ + 15*δ) := by
  obtain ⟨i,hi,b,hm,h,hr⟩ := hr
  let j := (12+k-i)%6
  have hj : (j:ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by unfold j; omega)
  have hv : root6 B^(i+j) = root6 B^k := by
    rw [pow_add,show j = (12+k-i)%6 from rfl,root6_mod hb,← pow_add,
      show i+(12+k-i) = 12+k by omega,pow_add,
      show (12:ℕ) = 6*2 from rfl,pow_mul,root6_pow hb,one_pow,one_mul]
  obtain ⟨c,hc,hac,hs'⟩ := spin_many hb he hd hs hm h i hr j
  rw [hv] at hs'
  have hh : ‖dir e a c - root6 B^k‖ ≤ ρ + 15*δ :=
    by linarith only [hs',mul_le_mul_of_nonneg_right hj hd]
  refine ⟨c,hc,hac,hh,k+3,by omega,a,ha,by rw [bond,distSymm]; exact hac,?_⟩
  rw [pow_add,root6_cube hb,mul_neg_one,show dir e c a = -dir e a c by unfold dir; ring,
    neg_sub_neg,norm_sub_rev]
  exact hh

def index (B : Bulk ℝ) (i j : ℤ) : ℂ := i + (j:ℂ)*root6 B

private theorem predecessor (hb : B.correct) (i j : ℤ) (n : ℕ)
    (hn : i.natAbs+j.natAbs = n+1) :
    ∃ p q : ℤ, p.natAbs+q.natAbs = n ∧
      ∃ k : ℕ, k ≤ 4 ∧ index B i j = index B p q + root6 B^k := by
  rcases lt_trichotomy i 0 with hi|hi|hi
  · refine ⟨i+1,j,by omega,3,by decide,?_⟩
    rw [root6_cube hb]
    simp only [index,Int.cast_add,Int.cast_one]; ring
  · subst i
    rcases lt_or_gt_of_ne (show j ≠ 0 by omega) with hj|hj
    · refine ⟨0,j+1,by omega,4,by decide,?_⟩
      rw [pow_succ,root6_cube hb]
      simp only [index,Int.cast_add,Int.cast_one]; ring
    refine ⟨0,j-1,by omega,1,by decide,?_⟩
    simp only [index,Int.cast_sub,Int.cast_one,pow_one]; ring
  refine ⟨i-1,j,by omega,0,by decide,?_⟩
  simp only [index,Int.cast_sub,Int.cast_one,pow_zero]; ring

/-- A path to the lattice site (i,j) costs at most
n(4+15n)δ in endpoint error for n = |i|+|j|. -/
theorem walk (hb : B.correct) (he : unit e) (hd : 0 ≤ δ)
    (hr : Regular X δ L u) (ha : a ∈ X) (hu : len a u ≤ 3) (h : Ready X B e a (4*δ))
    (i j : ℤ) (n : ℕ) (hn : i.natAbs+j.natAbs = n) (hl : 3 + 2*(n:ℝ) ≤ L) :
    ∃ b ∈ X, len b u ≤ 3 + 2*(n:ℝ) ∧ Ready X B e b ((4 + 15*(n:ℝ))*δ) ∧
      ‖dir e a b - index B i j‖ ≤ (n:ℝ)*(4 + 15*(n:ℝ))*δ := by
  induction n generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    exact ⟨a,ha,by simpa using hu,by simpa using h,by simp [hi,hj,dir,index]⟩
  | succ n ih =>
    obtain ⟨p,q,hpq,k,hk,he'⟩ := predecessor hb i j n hn
    rw [Nat.cast_succ] at hl ⊢
    have hl' : 3 + 2*(n:ℝ) ≤ L := by linarith only [hl]
    obtain ⟨b,hb',hu',hr',hv⟩ := ih p q hpq hl'
    have hs := hr.at_site hb' (hu'.trans hl')
    obtain ⟨c,hc,hbc,hstep,hnext⟩ := hr'.advance hb he hd hs hb' k hk
    refine ⟨c,hc,?_,?_,?_⟩
    · linarith only [len_triangle c b u,hu',len_symm b c,bond_upper hbc]
    · rw [show (4+15*((n:ℝ)+1))*δ = (4+15*(n:ℝ))*δ + 15*δ by ring]
      exact hnext
    rw [he',show dir e a c = dir e a b + dir e b c by unfold dir; ring,add_sub_add_comm]
    apply (norm_add_le _ _).trans
    linarith only [hv,hstep,mul_nonneg (Nat.cast_nonneg n) hd]

end PlanarLJ.Cap.Window
