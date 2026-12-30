/-
Haar means and second moments of the two real Grassmannian coefficients.
-/
import PolarHeat.ProjectionOrbit
import PolarHeat.GrassmannMean

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

open Module

def P (A B : Frame) := (Aᵀ * B).det
def U (A B : Frame) := ((project A * project B).trace - 1) / 2

theorem P_moments (h : Stiefel A) (k : Stiefel B) :
    (∫ g : SO, P (g.val * A) B ∂probability) = 0 ∧
    (∫ g : SO, (P (g.val * A) B)^2 ∂probability) = 1/84 := by
  have hd : finrank ℝ W = 84 := by
    rw [(WithLp.linearEquiv 2 ℝ (J → ℝ)).finrank_eq,wedge_dimension]
  have he (g : SO) : P (g.val * A) B = ⟪(wedgeOrbit A).f g,plucker B⟫ := (inner_plucker _ _).symm
  simp_rw [he]
  refine ⟨(wedgeOrbit A).centered (by omega) _,?_⟩
  rw [(wedgeOrbit A).square (r := 1) (fun g => (h.transform g).unit) (by omega),k.unit,hd]
  norm_num

theorem U_moments (h : Stiefel A) (k : Stiefel B) :
    (∫ g : SO, U (g.val * A) B ∂probability) = 0 ∧
    (∫ g : SO, (U (g.val * A) B)^2 ∂probability) = 1/44 := by
  have hd := trace_dimension
  have he (g : SO) : U (g.val * A) B = ⟪(projectorOrbit h).f g,component k⟫ / 2 :=
    congrArg (· / 2) (inner_component (h.transform g) k).symm
  simp_rw [he,div_pow]
  rw [integral_div,(projectorOrbit h).centered (by omega),zero_div,integral_div,
    (projectorOrbit h).square (r := 2) (fun g => (h.transform g).component_sq) (by omega),
    k.component_sq,hd]
  norm_num

end
end PolarHeat.Grassmann
