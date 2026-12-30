/-
Each matrix entry is a scaled inner product against its tangent basis vector.
-/
import PolarHeat.RealGrassmannTriples

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable (ht : finrank ℝ T = (3+s)*3)

theorem coordinate (p : Row s) (i : Fin 3) (x : T) :
    d.coordinates ht x p i = r * ⟪d.entry p i,x⟫ := by
  rw [← (d.basis ht).sum_repr x,map_sum,Matrix.sum_apply,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨q,j⟩ _
  rw [map_smul,d.basis_apply,d.coordinates_apply,Matrix.smul_apply,Matrix.single_apply,
    smul_eq_mul,real_inner_smul_right,mul_left_comm r,d.entry_dot]
  simp [eq_comm (a := p) (b := q),eq_comm (a := i) (b := j)]

end ShortBasis

end SymmetricPair
end
end PolarHeat
