import CapPushMove
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

/-- A finite grouped angle assignment. Each piece carries its own
orientation. The edge rule may depend on the whole configuration. -/
structure Drawing where
  E : Pt → Pt → Prop
  n : ℕ
  part : Fin n → Piece
  edge : Pt → Pt → ℂ

namespace Drawing

variable {B : Bulk ℝ} {J : KernelData B} {X : Config ℝ} {Z : Layer} {R : Drawing}

/-- A finite incidence identity: the angles at each site total two,
and each directed short edge occurs twice, including the outside.
The test functions are independent of all energies and all layers. -/
def Counts (R : Drawing) (X : Config ℝ) : Prop :=
  ∀ (d : Pt → ℝ) (k : Pt → Pt → ℝ), (∀ a b, (131/100:ℝ)^2 ≤ d2 a b → k a b = 0) →
    (∑ i, (R.part i).tally d k) =
      2 * vsum X (fun a => d a + vsum X (fun b => ind (a ≠ b ∧ R.E a b) * k a b))

structure Valid (R : Drawing) (X : Config ℝ) : Prop where
  extend : Extends X R.E
  site : ∀ i, (R.part i).rep ∈ X
  shape : ∀ i, (R.part i).Shape
  price : ∀ i, (R.part i).Price R.edge
  counts : R.Counts X

theorem turns_total (H : R.Counts X) :
    ∑ i, (R.part i).turns = 2*(X.length:ℝ) := by
  simpa only [Piece.turns,mul_zero,sum_zero,add_zero,sumConst,natR_real,mul_one]
    using H (fun _ => 1) (fun _ _ => 0) (by intros; rfl)

private theorem charge (E : Pt → Pt → Prop) (a b : Pt) (v : ℝ) (hv : 0 ≤ v) :
    4 * (ind (a ≠ b ∧ E a b) * (correction (d2 a b)/4*v)) ≤
      v * adjustment X E a b := by
  have hh : 0 ≤ (ind (blocked X a b):ℝ) := by unfold ind; split <;> norm_num
  have ha : 0 ≤ (ind (added X E a b):ℝ) := by unfold ind; split <;> norm_num
  have he : (ind (a ≠ b ∧ E a b):ℝ) * correction (d2 a b) = bondPay E a b := by
    unfold ind bondPay
    split <;> ring
  have h : bondPay E a b ≤ adjustment X E a b := by unfold adjustment; linarith only [hh,ha]
  exact le_trans (by rw [← he]; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left h hv)

theorem raw_le (H : R.Counts X) (f : Pt → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ i, (R.part i).raw f) ≤ vsum X (fun a => f a * graphPay X R.E a) := by
  have he := H (fun a => 3*Dcost/2*f a) (fun a b => correction (d2 a b)/4*f a) (by
    intro a b h
    simp only [correction,if_neg h.not_gt,zero_div,zero_mul])
  unfold Piece.raw
  rw [he,← sum_mul]
  apply sumCompare
  intro a _
  have hr := sumCompare X _ _ (fun b _ => charge (X:=X) R.E a b (f a) (hf a))
  rw [sum_mul,sum_mul] at hr
  unfold graphPay
  linarith only [hr]

theorem total_le (H : R.Valid X) (hb : B.correct) (hm : Margin J)
    (hn : X.Nodup) (hs : Loose X) : (∑ i, (R.part i).mass) ≤ delta B X := by
  have hp : 0 ≤ total2 X J.kernel := (J.comparison hb).positive X hn
  have h := raw_le H.counts (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at h
  unfold Piece.mass
  linarith only [h,hp,graph_bound hb hm hn hs H.extend]

theorem cost_total (H : R.Valid X) (hb : B.correct) (hm : Margin J)
    (hn : X.Nodup) (hs : Loose X) :
    (∑ i, (R.part i).cost) ≤ delta B X + √(2*(X.length:ℝ)*delta B X) := by
  have he := total_le H hb hm hn hs
  have hp (i) := Piece.mass_nonneg (H.shape i)
  have ht (i) := Piece.turns_nonneg (H.shape i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(R.part i).turns) (fun i => √(R.part i).mass)
  simp only [Real.sq_sqrt (hp _),Real.sq_sqrt (ht _),turns_total H.counts] at h
  rw [show (∑ i, (R.part i).cost) = (∑ i, (R.part i).mass) +
    ∑ i, √(R.part i).turns*√(R.part i).mass by simp only [Piece.cost,Finset.sum_add_distrib]]
  have hd : 0 ≤ delta B X := (Finset.sum_nonneg (fun i _ => hp i)).trans he
  exact add_le_add he ((Real.le_sqrt (Finset.sum_nonneg (by intros; positivity))
    (by positivity)).mpr (h.trans (mul_le_mul_of_nonneg_left he (by positivity))))

/-- The error bound has no dependence on the geometry of the hull,
the number of poor faces, or the degree of the graph. -/
def allowance (B : Bulk ℝ) (Z : Layer) (χ : Cut) :=
  2000*χ.L * Z.ε^2 * (delta B Z.X + √(2*(Z.X.length:ℝ)*delta B Z.X))

def transport (R : Drawing) (Z : Layer) (χ : Cut) :=
  Z.ε * ∑ i, (test Z χ (R.part i).rep*(R.part i).mass - (R.part i).raw (test Z χ))

theorem transport_bound (H : R.Valid Z.X) (hb : B.correct) (hm : Margin J)
    (hs : Loose Z.X) (χ : Cut) : |R.transport Z χ| ≤ allowance B Z χ := by
  unfold transport allowance
  rw [abs_mul,abs_of_pos Z.pos]
  have ht := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum
    (fun i _ => Piece.move Z χ (H.shape i)))
  rw [← Finset.mul_sum] at ht
  have hu := mul_le_mul_of_nonneg_left (cost_total H hb hm Z.sep.1 hs)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2000) χ.nonneg) Z.pos.le)
  exact (mul_le_mul_of_nonneg_left (ht.trans hu) Z.pos.le).trans_eq (by ring)

theorem move_le (H : R.Counts Z.X) (χ : Cut) :
    Z.ε * (∑ i, test Z χ (R.part i).rep*(R.part i).mass) ≤
      Z.ε * act Z χ (graphPay Z.X R.E) + R.transport Z χ := by
  have h := raw_le H (test Z χ) (fun _ => sq_nonneg _)
  change _ ≤ act Z χ (graphPay Z.X R.E) at h
  rw [transport,Finset.sum_sub_distrib]
  linarith only [mul_le_mul_of_nonneg_left h Z.pos.le]

theorem finite_floor (H : R.Valid Z.X) (hb : B.correct) (hm : Margin J)
    (hs : Loose Z.X) (χ : Cut) :
    Z.ε * (∑ i, test Z χ (R.part i).rep*(R.part i).mass) ≤
      Z.rest J χ + 3/16*χ.L*Z.ε^2*delta B Z.X + allowance B Z χ :=
  (move_le H.counts χ).trans (add_le_add (graph_floor hb hm hs H.extend χ)
    ((le_abs_self _).trans (transport_bound H hb hm hs χ)))

end Drawing
end PlanarLJ.Cap.Push
