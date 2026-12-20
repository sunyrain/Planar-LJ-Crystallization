import GaussColumn
import SpecNodes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

def gridFreq (j : ℤ) : ℝ := (j:ℝ)/18
def modes := Finset.Icc (-15:ℤ) 15

def Trig (d : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℤ) (c : ι → ℂ),
    (∀ i, |j i| ≤ (d:ℤ)) ∧ ∀ s, f s = ∑ i, c i * phase (gridFreq (j i)) s

theorem trig_const (a : ℂ) : Trig 0 (fun _ => a) := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => a,by simp,?_⟩
  simp [gridFreq,phase,phi]

theorem trig_three (a b c : ℂ) :
    Trig 1 (fun s => a + b*phase (1/18) s + c*phase (-1/18) s) := by
  refine ⟨Fin 3,inferInstance,![0,1,-1],![a,b,c],?_,?_⟩
  · intro i; fin_cases i <;> norm_num
  intro s
  rw [Fin.sum_univ_three]
  change _ = a * phase (gridFreq 0) s + b * phase (gridFreq 1) s + c * phase (gridFreq (-1)) s
  norm_num [gridFreq,show phase 0 s = 1 by simp [phase,phi]]

theorem Trig.mul {m n : ℕ} {f g : ℝ → ℂ} (hf : Trig m f) (hg : Trig n g) :
    Trig (m+n) (fun s => f s * g s) := by
  obtain ⟨ι,I,j,a,hj,ha⟩ := hf
  obtain ⟨κ,K,k,b,hk,hb⟩ := hg
  refine ⟨ι × κ,inferInstance,fun p => j p.1 + k p.2,fun p => a p.1 * b p.2,?_,?_⟩
  · rintro ⟨i,l⟩
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hj i) (hk l))
  intro s
  dsimp only
  rw [ha,hb,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [show gridFreq (j i + k l) = gridFreq (j i) + gridFreq (k l) by
    simp [gridFreq,add_div],phase_freq]
  ring

theorem Trig.collect {f : ℝ → ℂ} (h : Trig 15 f) :
    ∃ c : ℤ → ℂ, ∀ s, f s = ∑ j ∈ modes, c j * phase (gridFreq j) s := by
  obtain ⟨ι,I,j,a,hj,ha⟩ := h
  have hm : ∀ i ∈ Finset.univ, j i ∈ modes := by
    intro i _
    simpa [modes,abs_le] using hj i
  refine ⟨fun m => ∑ i with j i = m, a i,?_⟩
  intro s
  rw [ha,← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem phase_pair (s : ℝ) :
    phase (1/18) s = Complex.exp (↑(2*(Real.pi/36*s))*Complex.I) ∧
    phase (-1/18) s = Complex.exp (-↑(2*(Real.pi/36*s))*Complex.I) := by
  unfold phase phi
  push_cast
  constructor <;> congr 1 <;> ring

theorem trig_factor (a : ℝ) :
    Trig 1 (fun s => Complex.ofReal ((2*Real.sin (Real.pi/36*(s-a)))^2)) := by
  have he (s : ℝ) : Complex.ofReal ((2*Real.sin (Real.pi/36*(s-a)))^2) =
      2 - phase (1/18) (s-a) - phase (-1/18) (s-a) := by
    rw [show (2*Real.sin (Real.pi/36*(s-a)))^2 =
      2 - 2*Real.cos (2*(Real.pi/36*(s-a))) by
        rw [Real.cos_two_mul']; nlinarith [Real.sin_sq_add_cos_sq (Real.pi/36*(s-a))],
      (phase_pair _).1,(phase_pair _).2,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_cos,
      Complex.cos]
    push_cast
    ring
  convert trig_three 2 (-phase (1/18) (-a)) (-phase (-1/18) (-a)) using 1
  funext s
  rw [he,sub_eq_add_neg s,phase_sum,phase_sum]
  ring

theorem trig_product (S : Finset ℤ) :
    Trig S.card (fun s => Complex.ofReal (∏ a ∈ S, (2*Real.sin (Real.pi/36*(s-a)))^2)) := by
  induction S using Finset.induction_on with
  | empty => simpa using trig_const 1
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.add_comm]
    simp_rw [Finset.prod_insert ha,Complex.ofReal_mul]
    exact (trig_factor a).mul ih

theorem principal_spectrum :
    ∃ c : ℤ → ℂ, ∀ s, (principal s:ℂ) = ∑ j ∈ modes, c j * phase (gridFreq j) s := by
  have h := trig_product residues
  rw [show residues.card = 15 by decide] at h
  exact h.collect

end PlanarLJ.Spectral
