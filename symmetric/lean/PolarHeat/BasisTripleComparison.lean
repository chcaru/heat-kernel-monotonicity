/-
Multilinearity extends comparison from a tangent basis to every triple.
-/
import PolarHeat.BracketSums
import PolarHeat.IntrinsicCartanSystem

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

theorem triples_of_basis {ι : Type} [Fintype ι] (b : Basis ι ℝ T)
    (D : CartanMatrix.System T G)
    (h : ∀ i j k, D.P (M.jac (b k) (b i) (b j)) =
      ⁅⁅D.P (b i),D.P (b j)⁆,D.P (b k)⁆) : M.system.SameTriples D := by
  have hp (i j k) :
      D.P (M.project ⁅⁅M.P (b i),M.P (b j)⁆,M.P (b k)⁆) =
      ⁅⁅D.P (b i),D.P (b j)⁆,D.P (b k)⁆ := by
    rw [← M.P_jac,M.project_P,h]
  apply M.same_triples
  intro x y z
  rw [← M.project_P (M.jac z x y),M.P_jac,
    ← b.sum_repr x,← b.sum_repr y,← b.sum_repr z]
  simp only [map_sum,map_smul,Bracket.sum_left,Bracket.sum_right,Bracket.smul_left,
    Bracket.smul_right,hp]

end SymmetricPair
end
end PolarHeat
