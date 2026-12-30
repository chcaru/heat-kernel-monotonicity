/-
The outer-product integral is symmetric and intertwines the rotations.
-/
import PolarHeat.GrassmannOrbit
import Mathlib.MeasureTheory.Function.L2Space

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Orbit
variable (p : Orbit V)

theorem form (u v : V) :
    ⟪u,p.average v⟫ = ∫ g, ⟪p.f g,v⟫ * ⟪p.f g,u⟫ ∂probability := by
  have hc : Continuous (fun h => ⟪p.f h,v⟫ • p.f h) := (p.cont.inner (𝕜 := ℝ) (continuous_const (y := v))).smul p.cont
  rw [apply,← integral_inner (𝕜 := ℝ) (integrable hc)]
  simp only [real_inner_smul_right,real_inner_comm u]

theorem symmetric : p.average.toLinearMap.IsSymmetric := by
  intro u v
  change ⟪p.average u,v⟫ = ⟪u,p.average v⟫
  rw [real_inner_comm,p.form,p.form]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem commute (g : SO) (v : V) : p.act g (p.average v) = p.average (p.act g v) := by
  have hc : Continuous (fun h => ⟪p.f h,v⟫ • p.f h) := (p.cont.inner (𝕜 := ℝ) (continuous_const (y := v))).smul p.cont
  let L := (p.act g).toContinuousLinearMap
  rw [p.apply,p.apply,← left (fun h => ⟪p.f h,p.act g v⟫ • p.f h) g]
  refine (L.integral_comp_comm (integrable hc)).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change p.act g (⟪p.f h,v⟫ • p.f h) = _
  simp only [map_smul, ← p.moves,p.preserve]

end Orbit

end
end PolarHeat.Grassmann
