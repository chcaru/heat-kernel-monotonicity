/-
Root partitions lift to commuting tangent summands.
-/
import PolarHeat.CrossBracket
import PolarHeat.CommutingSummand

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

theorem side_summand (p : M.Partition h S) : M.Summand (M.side S) := by
  intro a ha b hb
  rw [M.side_orthogonal h p] at hb
  refine M.side_induction h (M.swap h p) (P := fun z => Commute (M.P a) (M.P z))
    ?_ ?_ ?_ hb
  · intro z hz
    exact (ha z hz).2.symm
  · intro i hi z hz
    exact M.side_commute_root h p ha hi hz
  · intro u v hu hv
    rw [map_add]
    exact hu.add_right hv

theorem side_disjoint {S' : Submodule ℝ F} (p : M.Partition h S)
    (ho : S' ≤ Sᗮ) : M.side S' ≤ (M.side S)ᗮ := by
  rw [M.side_orthogonal h p]
  intro v hv x hx
  exact hv x (orthogonal_le ho hx)

omit [FiniteDimensional ℝ T] in
theorem side_mono {S' : Submodule ℝ F} (le : S ≤ S') :
    M.side S ≤ M.side S' := by
  intro v hv x hx
  exact hv x (orthogonal_le le hx)

end SymmetricPair
end
end PolarHeat
