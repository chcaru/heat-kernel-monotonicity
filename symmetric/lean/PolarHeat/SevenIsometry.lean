/-
Metric normalization of the Cartan inclusion in the compact algebra.
-/
import PolarHeat.SevenGeneratorsNonzero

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

def scale (a : Fin 7 → V) := Real.sqrt (coefficient a (a 3))
def period (a : Fin 7 → V) := 2 * Real.pi * scale a

lemma scale_pos (g : Diagram 1 a) : 0 < scale a := by
  have h := norm_pos_iff.mpr (generators_ne g (root_simple a 3)).2
  unfold scale coefficient
  positivity

lemma period_pos (g : Diagram 1 a) : 0 < period a :=
  mul_pos (by positivity) (scale_pos g)

lemma scale_sq (a : Fin 7 → V) : scale a ^ 2 = coefficient a (a 3) :=
  Real.sq_sqrt (by unfold coefficient; positivity)

def flat (g : Diagram 1 a) : V →ₗᵢ[ℝ] alg a where
  toLinearMap := ((toral a).comp ((scale a)⁻¹ • LinearMap.id)).codRestrict (alg a)
    (fun _ => H_mem _ _)
  norm_map' t := by
    change ‖H a ((scale a)⁻¹ • t)‖ = ‖t‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      toral_dot g,real_inner_smul_left,real_inner_smul_right,← scale_sq a,
      real_inner_self_eq_norm_sq]
    have hs := scale_pos g
    field_simp

lemma flat_val (g : Diagram 1 a) (x : V) :
    (flat g x).val = H a ((scale a)⁻¹ • x) := rfl

end
end PolarHeat.Seven
