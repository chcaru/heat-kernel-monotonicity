/-
An explicit inverse for the linearized path equation at a stationary geodesic.
-/
import PolarHeat.PathPrimitive

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory
open scoped unitInterval

variable [CompleteSpace E]


omit [CompleteSpace E] in
def shear (A : E →L[ℝ] E) (h : ∀ u, A (A u) = 0) : E ≃L[ℝ] E where
  toFun u := u - A u
  invFun u := u + A u
  left_inv u := by simp only [map_sub,h,sub_zero,sub_add_cancel]
  right_inv u := by simp only [map_add,h,add_zero,add_sub_cancel_right]
  map_add' := by intros; rw [map_add]; abel
  map_smul' := by intros; rw [map_smul,smul_sub];rfl
  continuous_toFun := continuous_id.sub A.continuous
  continuous_invFun := continuous_id.add A.continuous

def integralPart (A : E →L[ℝ] E) : C(I,E) →L[ℝ] C(I,E) :=
  integrate.comp (A.compLeftContinuous ℝ I)

lemma integralPart_apply (A : E →L[ℝ] E) (u : C(I,E)) (t : I) :
    integralPart A u t = A (integrate u t) :=
  integrate_clm A u t

lemma square_zero (A : E →L[ℝ] E) (h : ∀ u, A (A u) = 0) (u : C(I,E)) :
    integralPart A (integralPart A u) = 0 := by
  have he : A.compLeftContinuous ℝ I (integralPart A u) = 0 := by
    ext t
    change A (integralPart A u t) = 0
    rw [integralPart_apply,h]
  exact (congrArg integrate he).trans (map_zero _)

end
end PolarHeat.Geometry
