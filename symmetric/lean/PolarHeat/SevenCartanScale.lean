/-
The compact trace form has the same scale on every simple root.
-/
import PolarHeat.SevenCartanForm

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

lemma adjacent_scale (g : Diagram 1 a) (i j : Fin 7) (e : cartan i j ≠ 0) :
    coefficient a (a i) = coefficient a (a j) := by
  have h := real_inner_comm (H a (a i)) (H a (a j))
  rw [root_form g (root_simple a j),root_form g (root_simple a i),
    real_inner_comm (a i),g.gram,one_mul] at h
  exact mul_right_cancel₀ (by exact_mod_cast e : (cartan i j:ℝ) ≠ 0) h.symm

lemma simple_scale (g : Diagram 1 a) (i : Fin 7) :
    coefficient a (a i) = coefficient a (a 3) := by
  have h02 := adjacent_scale g 0 2 (by decide)
  have h13 := adjacent_scale g 1 3 (by decide)
  have h23 := adjacent_scale g 2 3 (by decide)
  have h43 := adjacent_scale g 4 3 (by decide)
  have h54 := adjacent_scale g 5 4 (by decide)
  have h65 := adjacent_scale g 6 5 (by decide)
  fin_cases i <;> simp [h02,h13,h23,h43,h54,h65]

end
end PolarHeat.Seven
