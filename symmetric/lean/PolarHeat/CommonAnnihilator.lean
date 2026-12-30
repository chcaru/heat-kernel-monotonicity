/-
A single integer polynomial vanishing at all nonzero subset sums.
-/
import PolarHeat.RemoveZeroRoots
import PolarHeat.ConjugateRelation

open Filter Finset Polynomial
open scoped Topology Nat

namespace PolarHeat.RationalTest
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a b : K} {n d : ℕ} {p : ℤ[X]}

open scoped Classical
variable [FiniteDimensional ℚ K] (a : K) (j : K →ₐ[ℚ] ℂ)

theorem common_polynomial :
    ∃ p : ℤ[X], p.eval 0 ≠ 0 ∧ ∀ s ∈ active a, j (subsum a s) ∈ p.aroots ℂ := by
  let T := active a
  choose g hg using (fun s : T => annihilator (active_iff.mp s.2))
  let f : ℤ[X] := ∏ s : T, g s
  have hp : f.eval 0 ≠ 0 := by
    unfold f
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => (hg i).1
  refine ⟨f,hp,fun s hs => mem_aroots.mpr ⟨fun hz => hp (by simp [hz]),?_⟩⟩
  unfold f
  rw [map_prod]
  refine prod_eq_zero (mem_univ (⟨s,hs⟩ : T)) ?_
  have he := aeval_algHom_apply (j.restrictScalars ℤ) (subsum a s) (g ⟨s,hs⟩)
  exact he.trans (by rw [show aeval (subsum a s) _ = _ from (hg ⟨s,hs⟩).2,map_zero])

end
end PolarHeat.RationalTest
