/-
A weight of squared length strictly between one and two is outside the root lattice in the normalized scale.
-/
import PolarHeat.ExceptionalCutSpan
import PolarHeat.FundamentalWeight
import PolarHeat.ExceptionalPeriods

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

lemma Frame.outside_weight (h : Frame r a w) (i : Fin n)
    (hl : r < ‖w i‖^2) (hu : ‖w i‖^2 < 2*r) : w i ∉ lattice a := by
  intro he
  obtain ⟨k,hk⟩ := h.dual_int i (w i) he
  rw [weight,rescale,real_inner_smul_left,real_inner_self_eq_norm_sq] at hk
  have hp := h.pos
  have ha : (1:ℝ) < k := by
    rw [← hk,← div_eq_inv_mul,lt_div_iff₀ hp,one_mul]
    exact hl
  have hb : (k:ℝ) < 2 := by
    rw [← hk,← div_eq_inv_mul,div_lt_iff₀ hp]
    exact hu
  have : 1 < k := by exact_mod_cast ha
  have : k < 2 := by exact_mod_cast hb
  omega

end
end PolarHeat.Exceptional
