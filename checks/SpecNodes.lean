import CapKernel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap


def residues : Finset ℤ := {0,1,3,4,7,9,12,13,16,19,21,25,27,28,31}

def Node (x : ℝ) : Prop := ∃ n : ℤ, x = n ∧ n % 36 ∈ residues

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem finite_nodes : ∀ a b : Fin 36,
    ((a.val:ℤ)^2+a.val*b.val+(b.val:ℤ)^2) % 36 ∈ residues := by
  decide +kernel

theorem lattice_node {B : Bulk ℝ} (hb : B.correct) {p : Pt} (hp : Lattice B.b p) :
    Node (norm2 p) := by
  obtain ⟨i,j,rfl⟩ := hp
  refine ⟨i^2+i*j+j^2,?_,?_⟩
  · rw [triMetric hb.2.1,intR_real,intR_real]
    push_cast
    ring
  let a : Fin 36 := ⟨(i%36).toNat,by omega⟩
  let c : Fin 36 := ⟨(j%36).toNat,by omega⟩
  have ha : (a.val:ℤ) = i%36 := by dsimp [a]; omega
  have hc : (c.val:ℤ) = j%36 := by dsimp [c]; omega
  have h := finite_nodes a c
  rw [ha,hc] at h
  have he : (i^2+i*j+j^2) % 36 = ((i%36)^2+(i%36)*(j%36)+(j%36)^2) % 36 := by
    simp only [pow_two,Int.add_emod,Int.mul_emod,Int.emod_emod]
  rw [he]
  exact h

def principal (s : ℝ) := ∏ a ∈ residues, (2*Real.sin (Real.pi/36*(s-a)))^2

theorem principal_period (s : ℝ) : principal (s+36) = principal s := by
  unfold principal
  apply Finset.prod_congr rfl
  intro a _
  rw [show Real.pi/36*(s+36-a) = Real.pi/36*(s-a)+Real.pi by ring,Real.sin_add_pi]
  ring

theorem principal_nonneg (s : ℝ) : 0 ≤ principal s :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

theorem principal_node {s : ℝ} (h : Node s) :
    principal s = 0 ∧ HasDerivAt principal 0 s := by
  obtain ⟨n,rfl,hn⟩ := h
  have he : principal n = 0 := by
    apply Finset.prod_eq_zero hn
    have hid : (n:ℝ) - ((n%36:ℤ):ℝ) = 36*((n/36:ℤ):ℝ) := by
      exact_mod_cast (show n - n%36 = 36*(n/36) by omega)
    rw [hid,show Real.pi/36*(36*((n/36:ℤ):ℝ)) = ((n/36:ℤ):ℝ)*Real.pi by ring,
      Real.sin_int_mul_pi]
    norm_num
  have hd : DifferentiableAt ℝ principal (n:ℝ) := by
    unfold principal
    apply DifferentiableAt.fun_finset_prod
    intro a _
    fun_prop
  have hm : IsLocalMin principal (n:ℝ) :=
    Filter.Eventually.of_forall fun t => he.trans_le (principal_nonneg t)
  exact ⟨he,hm.deriv_eq_zero ▸ hd.hasDerivAt⟩

end PlanarLJ.Spectral
