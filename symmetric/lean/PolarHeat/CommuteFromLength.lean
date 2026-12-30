/-
Detect commuting transvections from length preservation along a ray.
-/
import PolarHeat.JacobiLoss
import PolarHeat.RootFrame
import PolarHeat.RootInfinitesimal

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

variable [Fintype (M.Root F)]

theorem commute_of_length (a : F) (v : T)
    (he : ∀ t : ℝ, (M.frame h).form (t • a) v = ‖v‖^2) :
    Commute (M.P a) (M.P v) := by
  conv => rhs; rw [M.projections h v,map_add,map_sum]
  apply Commute.add_right (h.abelian _ a.2 _ (F.starProjection_apply_mem v))
  apply Commute.sum_right
  intro j _
  by_cases ht : ⟪((M.roots h) j).a,a⟫ = 0
  · apply M.root_commute h j ((M.joint j.1).starProjection_apply_mem _)
    rw [← M.pairing,ht,mul_zero]
  have hi : (M.joint j.1).starProjection v = 0 := (M.frame h).perpendicular he j ht
  rw [hi,map_zero]
  exact Commute.zero_right _
end SymmetricPair
end
end PolarHeat
