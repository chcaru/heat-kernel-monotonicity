/-
Verification of both signed commutator equations for every toral direction.
-/
import PolarHeat.SevenPairs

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

open Subrotation

lemma pair_modes (g : Diagram 1 a) (i : Positive) (b : Bool) :
    pair a i b ∈ modes (alg_skew g) (flat g) (frequencies a i).a := by
  let j := (into (alg_skew g)).comp (flat g)
  let u := into (alg_skew g) (pair a i true)
  let v := into (alg_skew g) (pair a i false)
  have hu (x) : ⁅(j x).val,u.val⁆ = (2 * Real.pi * ⟪(frequencies a i).a,x⟫) • v.val := by
    rw [← angle g i x]
    exact H_P _ _ _
  have hv (x) : ⁅(j x).val,v.val⁆ = - ((2 * Real.pi * ⟪(frequencies a i).a,x⟫) • u.val) := by
    rw [← angle g i x]
    exact H_Q _ _ _
  apply (modes_mem _).mpr
  cases b
  · exact (plane_modes hu hv).2
  exact (plane_modes hu hv).1

end
end PolarHeat.Seven
