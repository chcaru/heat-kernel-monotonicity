/-
At rank four the common period lattice of the two universal covering groups is the same positive checkerboard.
-/
import PolarHeat.SpinCoordinates
import PolarHeat.PositivePeriods
import PolarHeat.IntrinsicFlatIdentification

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

abbrev checker := even (steps 3)

theorem checker_list : FlatList checker := by
  have t := family 0 (n := 3) le_rfl
  have d : ClassicalType.Data (turnLength ^ 2) (2 * (0 : ℕ)) 0 2 (steps 3)
      (factors 3 0) checker :=
    ⟨t.toChart,t.short,t.long,t.middle,t.rows,le_rfl,(even_le _).trans (cube_le _),
      fun h => (lt_irrefl _ h).elim,fun _ => even_le _⟩
  exact (d.positive_form t.toRange (.inr (.inl ⟨rfl,by norm_num,rfl⟩))).flat_list

end
end PolarHeat.RotationGroup
