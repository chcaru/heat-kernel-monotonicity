/-
A root or a doubled root with a unit evaluation supplies the normal displacement in a central cut.
-/
import PolarHeat.RootWitness

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

omit [Fintype ι] in
lemma rootWitness.middle {r : ℝ} (hr : 0 < r) (ha : rootWitness R (rescale r a))
    (hh : ‖a‖^2 = 2*r) (hv : ⟪a,z⟫ = r) :
    ∃ i, touched R z i ∧ 2*‖Deck.part R z i‖^2 = r := by
  obtain ⟨i,hi,h⟩ := ha.part (z := z) (by
    rw [rescale,real_inner_smul_left,hv,inv_mul_cancel₀ hr.ne'])
  refine ⟨i,hi,?_⟩
  rw [h,rescale,norm_smul,mul_pow,Real.norm_of_nonneg (by positivity),hh]
  field_simp

omit [Fintype ι] in
lemma rootWitness.doubled {r : ℝ} (hr : 0 < r) (ha : rootWitness R ((2:ℝ) • rescale r a))
    (hh : ‖a‖^2 = r) (hv : ⟪a,z⟫ = r/2) :
    ∃ i, touched R z i ∧ 2*‖Deck.part R z i‖^2 = r/2 := by
  obtain ⟨i,hi,h⟩ := ha.part (z := z) (by
    rw [rescale,real_inner_smul_left,real_inner_smul_left,hv];field_simp)
  refine ⟨i,hi,?_⟩
  rw [h,rescale,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),hh]
  field_simp
end
end PolarHeat
