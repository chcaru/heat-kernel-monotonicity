/-
The adjoint price is strictly below twice the unrestricted price and minimizes on integral columns.
-/
import PolarHeat.ExceptionalTablePrices

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

theorem Table.Prices.half (p : T.Prices j) (ht : T.Checked) (hm : 0 ≤ m) :
    T.price m j < 2 * T.price m T.first := by
  have hp : 0 < (T.δ : ℝ) := by exact_mod_cast ht.δpos
  have hd : (T.M j j:ℝ) < 2*T.M T.first T.first := by exact_mod_cast p.more
  have hc : (column T.roots j:ℝ) ≤ 2*column T.roots T.first := by exact_mod_cast p.slope
  unfold Table.price
  have hv := div_lt_div_of_pos_right hd hp
  rw [mul_div_assoc] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left hc hm]

theorem Table.Prices.unique (p : T.Prices j) (ht : T.Checked) (hm : 0 ≤ m)
    (hi : T.allowed i) (he : T.price m i ≤ T.price m j) : i = j := by
  have hp : 0 < (T.δ : ℝ) := by exact_mod_cast ht.δpos
  have hc : (column T.roots j:ℝ) ≤ column T.roots i := by exact_mod_cast (p.lower i hi).2
  apply p.strict i hi
  refine le_antisymm ?_ (p.lower i hi).1
  have hd : (T.M i i:ℝ)/T.δ ≤ (T.M j j:ℝ)/T.δ := by
    unfold Table.price at he
    linarith only [he,mul_le_mul_of_nonneg_left hc hm]
  exact_mod_cast (div_le_div_iff_of_pos_right hp).mp hd

end
end PolarHeat.Exceptional
