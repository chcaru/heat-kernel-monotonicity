/-
The full additive selection rule for type A, allowing arbitrary integer coefficients.
-/
import PolarHeat.CyclicCharacter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}
open Harmonic Spacing

lemma charge_total {α : Type} (t : Finset α) (b : α → ℤ) (f : α → Finset (Fin n))
    (h : Frame r e) :
    Charge e (∑ j ∈ t, b j • omega r e (f j)) (∑ j ∈ t, b j * (f j).card) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact fun i => ⟨0,by simp [projection]⟩
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact ((h.charge _).smul _).add ih

theorem Frame.selection (h : Frame r e) (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (b : Fin n → ℤ) :
    integerOn L (∑ j, b j • omega r e (Iio j)) ↔
      (index e L:ℤ) ∣ ∑ j, b j * j.val := by
  simpa only [Fin.card_Iio] using h.congruence lo hi (charge_total univ b Iio h)

end
end PolarHeat.TypeA
