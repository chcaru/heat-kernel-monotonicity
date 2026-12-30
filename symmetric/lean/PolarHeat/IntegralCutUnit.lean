/-
Equality in the length comparison forces a signed axis.
-/
import PolarHeat.IntegralCutNorm

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

lemma Chart.signed_unit (h : Chart r f) (hz : z ∈ cube f)
    (hc : InCell (even f) z) (hn : z ≠ 0) : ∃ i, z = f i ∨ z = -f i := by
  have hu := h.unit_bound hz hc
  obtain ⟨i,hi⟩ : ∃ i, entry r f z i ≠ 0 := by
    by_contra! he
    exact hn (h.ext (fun i => by rw [he];simp [entry]))
  obtain ⟨k,hk⟩ := h.cube_entry hz i
  rw [hk] at hi
  have he : k ≠ 0 := by exact_mod_cast hi
  refine ⟨i,?_⟩
  have hr := h.positive
  rcases lt_or_gt_of_ne he with h₁|h₁
  · have hl : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h₁
    right
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    have ha := norm_add_sq_real z (f i)
    rw [h.size,real_inner_comm,h.value,hk] at ha
    nlinarith
  have hl : 1 ≤ (k:ℝ) := by exact_mod_cast Int.add_one_le_of_lt h₁
  left
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have ha := norm_sub_sq_real z (f i)
  rw [h.size,real_inner_comm,h.value,hk] at ha
  nlinarith

end
end PolarHeat.ClassicalType
