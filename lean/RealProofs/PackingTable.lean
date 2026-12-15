import Spectrum

/- Appendix B. This separates the geometric estimates, the finite table
   inequalities and their consequence for any admissible chain of sites. -/
open PlanarLJ.Model PlanarLJ.Analysis
noncomputable section
namespace PlanarLJ.RealCheck

abbrev Bin := Fin 166

structure Table where
  gap : Bin → Bin → ℕ
  score : ℕ → Bin → ℤ
  best : ℕ → Bin → ℤ

def Legal (T : Table) (m : ℕ) (i : Bin) :=
  0 < m ∧ m < 720 ∧ T.gap i 0 ≤ m ∧ T.gap i 0 ≤ 720-m

/-- Upper inequalities only. Values for forbidden starts do not need an
abstract negative infinity. The indices in every predecessor step are positive. -/
structure ValidTable (T : Table) : Prop where
  keep : ∀ m i, m < 719 → T.best m i ≤ T.best (m+1) i
  start : ∀ m i, Legal T m i → T.score m i ≤ T.best m i
  extend : ∀ m i j, Legal T m i → T.gap i j < m →
    T.best (m - T.gap i j) j + T.score m i ≤ T.best m i
  cap : ∀ i, T.best 719 i ≤ 21013107

inductive Path (T : Table) : ℕ → Bin → ℤ → Prop where
  | first {m i} (h : Legal T m i) : Path T m i (T.score m i)
  | append {m i n j z} (h : Legal T m i) (p : Path T n j z) (gap : n + T.gap i j ≤ m) :
      Path T m i (z + T.score m i)

theorem prefix_best {T : Table} (v : ValidTable T) (i : Bin) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 719) : T.best a i ≤ T.best b i := by
  induction hab with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (v.keep _ _ (by omega))

theorem path_bound {T : Table} (v : ValidTable T) {m i z} (p : Path T m i z) :
    0 < m ∧ m < 720 ∧ z ≤ T.best m i := by
  induction p with
  | first h => exact ⟨h.1,h.2.1,v.start _ _ h⟩
  | @append m i n j z h _ gap ih =>
    obtain ⟨hn,_,hz⟩ := ih
    have hm := h.2.1
    have hp : z ≤ T.best (m-T.gap i j) j :=
      hz.trans (prefix_best v j (by omega) (by omega))
    exact ⟨h.1,hm,(add_le_add hp le_rfl).trans (v.extend m i j h (by omega))⟩

def Achievable (T : Table) (z : ℤ) := z = 0 ∨ ∃ m i, Path T m i z

theorem dp_cap {T : Table} (v : ValidTable T) {z : ℤ} (p : Achievable T z) :
    z ≤ 21013107 := by
  rcases p with rfl | ⟨m,i,h⟩
  · norm_num
  obtain ⟨_,hm,hz⟩ := path_bound v h
  exact hz.trans ((prefix_best v i (by omega) le_rfl).trans (v.cap i))

/-- In the paper's normalization, packScore is 25 W. -/
def Wsum (Y : Config ℝ) := vsum Y (packScore packingParameter origin east) / 25

def farAllowance : ℝ :=
  let r : ℝ := 183/100
  let w := r - 1/2
  (2*(1+6*(6/100)/r)) * (2/w^4*(1-3/(6*w^2)))

def printedBound : ℝ := 2677927145145986528997/844072380199772500000

theorem certificate_arithmetic :
    farAllowance + (21013107-260975)/(10:ℝ)^7 = printedBound ∧
    printedBound < 1983/625 := by
  norm_num [farAllowance,printedBound]

/-- Geometry still required: bin the near sites in increasing angle, justify
the gap restrictions, and bound near weights and far weights with common credits.
No bound on the optimal score appears in this input. -/
def BinGeometry (T : Table) :=
  ∀ Y : Config ℝ, Sep 1 (east::Y) → origin ∈ Y → Y.length ≤ 1088 →
    (∀ z ∈ Y, d2 origin z ≤ 121) →
    ∃ (U V : Config ℝ) (credit : ℝ) (z : ℤ), Y.Perm (U ++ V) ∧ Achievable T z ∧
      Wsum U ≤ credit + (z:ℝ)/10^7 ∧ Wsum V ≤ farAllowance - credit - 260975/10^7

theorem packing_of_table {T : Table} (v : ValidTable T) (geometry : BinGeometry T) :
    Packing11 ℝ := by
  intro Y hy ho hl hd
  obtain ⟨U,V,b,z,hperm,hz,hu,hv⟩ := geometry Y hy ho hl hd
  have step : Wsum Y = Wsum U + Wsum V := by
    unfold Wsum
    rw [vsumPerm hperm, appendSum, add_div]
  have hc : (z:ℝ) ≤ 21013107 := by exact_mod_cast dp_cap v hz
  have hup : Wsum Y ≤ printedBound := by
    rw [← certificate_arithmetic.1,step]
    linarith
  have hs := lt_of_le_of_lt hup certificate_arithmetic.2
  unfold Wsum at hs
  linarith

end PlanarLJ.RealCheck
