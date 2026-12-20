import CapPushSplit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Classical

/-- The two rays are ordered counterclockwise through the sector.
The exterior sector has the complementary angle. -/
structure Sector where
  x : Pt
  y : Pt
  z : Pt
  α : ℝ

def Sector.out (s : Sector) := (s.x,s.y)
def Sector.back (s : Sector) := (s.x,s.z)

def Sector.tally (d : Pt → ℝ) (k : Pt → Pt → ℝ) (s : Sector) :=
  d s.x*s.α + k s.x s.y + k s.x s.z

def Sector.current (f : Pt → Pt → ℂ) (s : Sector) :=
  (f s.x s.y - f s.x s.z)/2

def Sector.weight (a : Pt) (s : Sector) := if a = s.x then s.α else 0

def darts (X : Config ℝ) (E : Pt → Pt → Prop) : List (Pt × Pt) :=
  X.flatMap fun a => (X.filter fun b => @decide (a ≠ b ∧ E a b) (Classical.propDecidable _)).map (Prod.mk a)

/-- Incidence conditions on a finite list of sectors. The two
permutations encode the two sides of each directed bond. -/
structure Fans (X : Config ℝ) (E : Pt → Pt → Prop) (L : List Sector) : Prop where
  first : (L.map Sector.out).Perm (darts X E)
  last : (L.map Sector.back).Perm (darts X E)
  angle : ∀ a ∈ X, vsum L (Sector.weight a) = 2

theorem list_vsum {ι : Type} (L : List ι) (f : ι → ℝ) : (L.map f).sum = vsum L f := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,List.sum_cons,ih]; rfl

theorem map_flat_sum {ι κ M : Type} [AddCommMonoid M] (L : List ι)
    (f : ι → List κ) (g : κ → M) :
    ((L.flatMap f).map g).sum = (L.map (fun a => ((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

variable {X : Config ℝ} {E : Pt → Pt → Prop} {L : List Sector}

theorem Fans.sites (H : Fans X E L) {s : Sector} (hs : s ∈ L) :
    s.x ∈ X ∧ s.y ∈ X ∧ s.z ∈ X := by
  have hm {a b : Pt} (hd : (a,b) ∈ darts X E) : a ∈ X ∧ b ∈ X := by
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hd
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨hx,(List.mem_filter.mp hy).1⟩
  have h₁ := hm (a:=s.x) (b:=s.y) (H.first.mem_iff.mp (List.mem_map.mpr ⟨s,hs,rfl⟩))
  have h₂ := hm (a:=s.x) (b:=s.z) (H.last.mem_iff.mp (List.mem_map.mpr ⟨s,hs,rfl⟩))
  exact ⟨h₁.1,h₁.2,h₂.2⟩

private theorem angle_sums (H : Fans X E L) (hn : X.Nodup) (d : Pt → ℝ) :
    vsum L (fun s => d s.x*s.α) = 2*vsum X d := by
  have h (s : Sector) (hs : s ∈ L) :
      d s.x*s.α = vsum X (fun a => d a*Sector.weight a s) := by
    rw [← list_vsum,← List.sum_toFinset _ hn]
    simp only [Sector.weight,mul_ite,mul_zero,Finset.sum_ite_eq',
      if_pos (List.mem_toFinset.mpr (H.sites hs).1)]
  rw [vsumCongr L h,sum_switch L X (fun s a => d a*Sector.weight a s),← sum_mul]
  apply vsumCongr
  intro a ha
  rw [sum_mul,H.angle a ha,mul_comm]

private theorem darts_sum (X : Config ℝ) (E : Pt → Pt → Prop) (k : Pt → Pt → ℝ) :
    vsum (darts X E) (fun t => k t.1 t.2) =
      vsum X (fun a => vsum X (fun b => ind (a ≠ b ∧ E a b) * k a b)) := by
  rw [darts,sumFlat]
  apply vsumCongr
  intro a _
  rw [sumMap,← sumFiltered X (k a) (fun b => a ≠ b ∧ E a b)]
  apply vsumCongr
  intro b _
  by_cases h : a ≠ b ∧ E a b <;> simp [ind,h]

theorem Fans.tally (H : Fans X E L) (hn : X.Nodup) (d : Pt → ℝ) (k : Pt → Pt → ℝ) :
    (L.map (Sector.tally d k)).sum =
      2*vsum X (fun a => d a + vsum X (fun b => ind (a ≠ b ∧ E a b) * k a b)) := by
  have h₁ := (vsumPerm H.first _).trans (darts_sum X E k)
  have h₂ := (vsumPerm H.last _).trans (darts_sum X E k)
  rw [sumMap] at h₁ h₂
  simp only [Sector.out,Sector.back] at h₁ h₂
  rw [list_vsum]
  unfold Sector.tally
  simp only [sum_add,angle_sums H hn,h₁,h₂]
  ring

/-- Cancellation is algebraic, even before using oddness of the edge
values or choosing a test on each unoriented edge. -/
theorem Fans.current (H : Fans X E L) (f : Pt → Pt → ℂ) :
    (L.map (Sector.current f)).sum = 0 := by
  have hp := ((H.first.trans H.last.symm).map (fun t => f t.1 t.2)).sum_eq
  simp only [List.map_map,Function.comp_def,Sector.out,Sector.back] at hp
  have he (s : Sector) : Sector.current f s =
      (2:ℂ)⁻¹*f s.x s.y + (-(2:ℂ)⁻¹)*f s.x s.z := by rw [Sector.current]; ring
  simp only [show Sector.current f = _ from funext he,List.sum_map_add,List.sum_map_mul_left,hp]
  ring

end PlanarLJ.Cap.Push
