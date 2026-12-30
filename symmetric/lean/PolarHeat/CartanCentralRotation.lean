/-
The centrality test is invariant under the entire isotropy group.
-/
import PolarHeat.CartanCentrality
import PolarHeat.MatrixTravel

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

lemma central_transport (hu : U ∈ M.K) (g : M.CentralAt V) : M.CentralAt (U*V) := by
  intro z
  have he := congrArg (conj U) (g (M.action (star U) z))
  rw [M.conj_prod hu.1,conj_neg,M.conj_prod hu.1] at he
  have hv : conj U (M.P (M.action (star U) z)) = M.P z := by
    rw [M.P_action (M.K_inv hu)]
    change conj U (conj (star U) (M.P z)) = _
    rw [← conj_mul,(M.unitary hu.1).1,conj_one]
  rwa [hv,← conj_mul] at he

lemma central_rotate (hu : U ∈ M.K) (g : M.CentralAt (M.travel v)) :
    M.CentralAt (M.travel (M.action U v)) := by
  have he := M.same_symmetry (M.travel_mem (M.action U v)) (M.mul hu.1 (M.travel_mem v))
    (M.point_action hu v)
  intro z
  rw [he]
  exact M.central_transport hu g z

lemma central_bracket (hu : U ∈ M.G) (g : M.CentralAt U) (x y : T) :
    ⁅M.P x,M.P y⁆ (U M.o) = 0 :=
  M.fixes hu (M.bracket_mem x y).1 (odd_bracket (g x) (g y))

end SymmetricPair
end
end PolarHeat
