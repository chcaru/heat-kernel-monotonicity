/-
Orthonormal data in any dimension strictly above two.
-/
import PolarHeat.MirrorCentralCommute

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

variable [FiniteDimensional ℝ T]

theorem orthogonal_triple (W : Submodule ℝ T) (hd : 2 < finrank ℝ W) :
    ∃ u ∈ W, ∃ v ∈ W, ∃ w ∈ W, ‖u‖ = 1 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ⟪u,v⟫ = 0 ∧ ⟪u,w⟫ = 0 ∧ ⟪v,w⟫ = 0 := by
  let E := stdOrthonormalBasis ℝ W
  let i : Fin (finrank ℝ W) := ⟨0,by omega⟩
  let j : Fin (finrank ℝ W) := ⟨1,by omega⟩
  let k : Fin (finrank ℝ W) := ⟨2,hd⟩
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hjk : j ≠ k := by simp [j,k]
  exact ⟨_,(E i).property,_,(E j).property,_,(E k).property,E.orthonormal.1 i,
    fun e => E.orthonormal.ne_zero j (Subtype.ext e),
    fun e => E.orthonormal.ne_zero k (Subtype.ext e),E.orthonormal.inner_eq_zero hij,
    E.orthonormal.inner_eq_zero hik,E.orthonormal.inner_eq_zero hjk⟩

end SymmetricPair
end
end PolarHeat
