/-
The linear double rotation in the four-dimensional corollary.
-/
import PolarHeat.EvenGrid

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

open scoped ContDiff

variable {b : Fin 4 → V}
namespace Chart

def doubleRotation (r : ℝ) (b : Fin 4 → V) : V →ₗ[ℝ] V where
  toFun x := ∑ i, entry r b x i • blocks b i
  map_add' := by
    intro x y
    simp [entry,inner_add_right,add_smul,sum_add_distrib]
  map_smul' := by
    intro a x
    simp [entry,real_inner_smul_right,smul_sum,smul_smul]

theorem double_axis (h : Chart r b) (i) : doubleRotation r b (b i) = blocks b i := by
  simp [doubleRotation,h.kronecker,ite_smul]

theorem rebuild (h : Chart r f) (x) : ∑ i, entry r f x i • f i = x := by
  apply h.ext
  intro j
  rw [entry,inner_sum]
  simp [real_inner_smul_right,h.dual,entry]

end Chart
end
end PolarHeat.ClassicalType
