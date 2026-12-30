/-
The single sign change exchanging the two half-spin lattices in arbitrary rank.
-/
import PolarHeat.SpinExtension
import PolarHeat.SpinCompanion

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

variable {b : Fin (n+1) → V}

omit [InnerProductSpace ℝ V] in
lemma cube_sign_aux (h : ∀ i, b i = f i ∨ b i = -f i) : cube b ≤ cube f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases h i with hi|hi <;> rw [hi]
  · exact unit_mem _ _
  exact (cube f).neg_mem (unit_mem _ _)

theorem Chart.exchange (h : Chart r f) :
    ∃ T : V ≃ₗᵢ[ℝ] V, T (f 0) = -f 0 ∧ (∀ i, i ≠ 0 → T (f i) = f i) ∧
      even (T ∘ f) = even f ∧ cube (T ∘ f) = cube f ∧
      extension (T ∘ f) = even f ⊔ Submodule.span ℤ {halfSum f - f 0} := by
  let a : Mirror V := ⟨f 0,0⟩
  let T := a.linear
  have ht : T (f 0) = -f 0 := mirror_neg (w := a) one_ne_zero (by simp [a])
  have hi (i) (e : i ≠ 0) : T (f i) = f i := by
    rw [show T = a.linear from rfl,Mirror.linear_eq]
    simp [a,h.hf.ortho 0 i (Ne.symm e)]
  have he : even (T ∘ f) = even f := by
    apply le_antisymm <;> apply even_sign_aux <;> intro i <;>
      by_cases e : i = 0 <;> simp [e,hi,ht]
  refine ⟨T,ht,hi,he,?_,?_⟩
  · apply le_antisymm <;> apply cube_sign_aux <;> intro i <;>
      by_cases e : i = 0 <;> simp [e,hi,ht]
  have hh : halfSum (T ∘ f) = halfSum f - f 0 := by
    have hf (i) : (T ∘ f) i = f i - if i = 0 then (2:ℝ) • f i else 0 := by
      by_cases e : i = 0
      · simp [e,ht,two_smul]
      simp [e,hi]
    simp only [halfSum,hf,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]
    module
  rw [extension,he,hh]

end
end PolarHeat.ClassicalType
