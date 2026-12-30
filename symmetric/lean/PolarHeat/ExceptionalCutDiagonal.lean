/-
Reading diagonal comparisons in the certified inverse Cartan matrix.
-/
import PolarHeat.ExceptionalCutMinimum
import PolarHeat.CartanRoots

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

lemma Table.Data.first_size (h : T.Data r a w L Q) (ht : T.Checked)
    (hs : T.M T.first T.first < 2*T.δ) (hm : ∀ i, T.M T.first T.first ≤ T.M i i) :
    (∀ i j, 0 ≤ ⟪w i,w j⟫) ∧ r < ‖w T.first‖^2 ∧ ‖w T.first‖^2 < 2*r ∧
      ∀ i, ‖w T.first‖^2 ≤ ‖w i‖^2 := by
  have hδ : 0 < (T.δ:ℝ) := by exact_mod_cast ht.δpos
  have hr := h.pos
  refine ⟨fun i j => ?_,?_,?_,fun i => ?_⟩
  · rw [h.gram]
    exact (div_pos (mul_pos hr (by exact_mod_cast ht.positive i j)) hδ).le
  · rw [← real_inner_self_eq_norm_sq,h.gram,lt_div_iff₀ hδ]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast ht.large _) hr
  · rw [← real_inner_self_eq_norm_sq,h.gram,div_lt_iff₀ hδ,mul_comm 2,mul_assoc]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hs) hr
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq (w i),h.gram,h.gram]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hm i) hr.le) hδ.le

end
end PolarHeat.Exceptional
