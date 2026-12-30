/-
All directions of the matrix orbit derivative, including zero frequencies and singular walls.
-/
import PolarHeat.RootPlane
import PolarHeat.RootResolution
import PolarHeat.OrbitDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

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

variable {z : T} (hz : z ∈ M.joint i.1)

open Real

include hz in
theorem d_root (v : F) :
    fderiv ℝ M.point v z = sinc ⟪M.weight h i,v⟫ • M.travel v (M.P z M.o) := by
  by_cases ht : ⟪M.weight h i,v⟫ = 0
  · rw [M.d_commuting (M.root_commute h i hz v ht),ht,sinc_zero,one_smul]
  have he := M.d_stabilizer (M.rotation_mem h i z) v
  rw [M.generator_action h i hz v,map_smul,M.generator_endpoint h i hz v] at he
  rw [sinc_of_ne_zero ht,div_eq_inv_mul,← smul_smul,← he,inv_smul_smul₀ ht]

variable [Fintype (M.Root F)]

def jacobi (h : M.Flat F) (v : F) : T →L[ℝ] T :=
  F.starProjection + ∑ i : M.Root F,
    sinc ⟪M.weight h i,v⟫ • (M.joint i.1).starProjection

theorem jacobi_apply (v : F) (z : T) :
    M.jacobi h v z = F.starProjection z + ∑ i : M.Root F,
      sinc ⟪M.weight h i,v⟫ • (M.joint i.1).starProjection z := by
  simp only [jacobi,_root_.add_apply,_root_.sum_apply,_root_.smul_apply]

theorem d_point (v : F) (z : T) :
    fderiv ℝ M.point v z = M.travel v (M.P (M.jacobi h v z) M.o) := by
  conv => lhs; rw [M.projections h z]
  rw [map_add,map_sum,M.d_commuting (h.abelian _ v.2 _ (F.starProjection_apply_mem z)),
    M.jacobi_apply,map_add,map_sum,_root_.add_apply,map_add,_root_.sum_apply,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [M.d_root h j ((M.joint j.1).starProjection_apply_mem z),map_smul,
    _root_.smul_apply,map_smul]

end SymmetricPair
end
end PolarHeat
