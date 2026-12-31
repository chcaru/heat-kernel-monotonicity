/-
Verify the signed frequencies with their 2π conversion factor on generators.
-/
import PolarHeat.GrassmannFrequencySpan

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

lemma short_angle (x : plane s) (i : Fin 3) : 2*π*⟪short s i,x⟫ = angle x i := rfl

lemma short_mode (a : Fin s) (i : Fin 3) :
    shortVector i a ∈ Subrotation.modes (skewed s) (j s) (short s i) := by
  apply (Subrotation.modes_mem _).mpr
  intro x
  change ⁅x.val.val,⁅x.val.val,(shortVector i a).val⁆⁆ =
    -((2*π*⟪short s i,x⟫)^2 • (shortVector i a).val)
  rw [shortVector,basisVector_val,short_angle,short_square]

lemma long_mode (s : ℕ) (i k : Fin 3) (b : Bool) :
    longVector s i k b ∈ Subrotation.modes (skewed s) (j s) (long s i k b) := by
  apply (Subrotation.modes_mem _).mpr
  intro x
  change ⁅x.val.val,⁅x.val.val,(longVector s i k b).val⁆⁆ =
    -((2*π*⟪long s i k b,x⟫)^2 • (longVector s i k b).val)
  cases b <;> simp only [long,longVector,Bool.false_eq_true,if_true,if_false,Submodule.coe_add,
    Submodule.coe_sub,cross,basisVector_val,inner_add_left,inner_neg_left,mul_add,mul_neg,short_angle]
  · rw [← sub_eq_add_neg]
    exact difference_square x i k
  exact sum_square x i k

end Flat

end
end PolarHeat.ThreePlane
