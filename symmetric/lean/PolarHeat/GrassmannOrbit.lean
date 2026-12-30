/-
Average the rank-one outer product of a real rotation orbit.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import PolarHeat.GrassmannHaar
import Mathlib.Analysis.InnerProductSpace.LinearMap

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Orbit (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  act : SO → V →ₗ[ℝ] V
  preserve : ∀ g x y, ⟪act g x, act g y⟫ = ⟪x,y⟫
  irreducible : ∀ W : Submodule ℝ V, (∀ g, ∀ v ∈ W, act g v ∈ W) → W = ⊥ ∨ W = ⊤
  f : SO → V
  moves : ∀ g h, act g (f h) = f (g*h)
  cont : Continuous f

namespace Orbit
variable (p : Orbit V)

def average : V →L[ℝ] V := ∫ g, rankOne ℝ (p.f g) (p.f g) ∂probability

theorem integrable {W : Type} [NormedAddCommGroup W] {f : SO → W} (h : Continuous f) :
    Integrable f probability :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem apply (v : V) : p.average v = ∫ g, ⟪p.f g,v⟫ • p.f g ∂probability := by
  have hf : Continuous (fun g => rankOne ℝ (p.f g) (p.f g)) :=
    ((rankOne ℝ).continuous.comp p.cont).clm_apply p.cont
  unfold average
  rw [ContinuousLinearMap.integral_apply (integrable hf)]
  rfl

end Orbit

end
end PolarHeat.Grassmann
