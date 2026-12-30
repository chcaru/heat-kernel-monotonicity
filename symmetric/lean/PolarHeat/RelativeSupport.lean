/-
A supporting functional at a relative interior point is constant on the whole convex hull.
-/
import PolarHeat.TorusNormals
import PolarHeat.RelativeExtension

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [FiniteDimensional ℝ V] in
theorem relative_support (F : StrongDual ℝ V) {S : Set V}
    (hp : ∀ z ∈ S,F (q-z) ≤ 0)
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ S))
    (hz : z ∈ S) : F (q-z) = 0 := by
  have he : convexHull ℝ S ⊆ {y | F q ≤ F y} :=
    convexHull_min (fun y hy => show F q ≤ F y from sub_nonpos.mp (by rw [← map_sub];exact hp _ hy))
      (convex_halfSpace_ge F.toLinearMap.isLinear (F q))
  refine le_antisymm (hp _ hz) ?_
  obtain ⟨t,hm,ht⟩ := relative_extension hq (subset_convexHull ℝ S hz)
  have hl : F q ≤ F (t • (q-z) + q) := he ht
  rw [map_add,map_smul,smul_eq_mul] at hl
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t*F (q-z)) hm
end
end PolarHeat
