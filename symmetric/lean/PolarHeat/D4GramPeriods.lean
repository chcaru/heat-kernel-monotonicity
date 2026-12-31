/-
The recovered axes give the original lattice exactly.
-/
import PolarHeat.D4CoordinateAxes

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

lemma rotated_lattice (x a b c : V) :
    even (rotated x a b c) = Submodule.span ℤ ({x,a,b,c} : Set V) := by
  let f := rotated x a b c
  have hu : f 0 + f 2 = x := by simp [f,rotated]
  have hv : f 0 + f 1 = a := by simp only [f,rotated,Matrix.cons_val]; module
  have hw : f 0 - f 1 = b := by simp only [f,rotated,Matrix.cons_val]; module
  have hz : f 2 + f 3 = c := by simp only [f,rotated,Matrix.cons_val]; module
  change even f = _
  rw [nodes,hu,hv,hw,hz]
end FlatBlocks
end
end PolarHeat
