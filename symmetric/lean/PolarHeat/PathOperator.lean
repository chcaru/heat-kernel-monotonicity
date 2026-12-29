/-
Pointwise action of a continuous family of linear operators in the uniform norm.
-/
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]


/-- Evaluation, simultaneously at each point of a compact space. -/
def actLinear : C(X,E →L[ℝ] F) →ₗ[ℝ] C(X,E) →ₗ[ℝ] C(X,F) where
  toFun L :=
    { toFun := fun f => ⟨fun x => L x (f x), L.continuous.clm_apply f.continuous⟩
      map_add' := by intro f g; ext x; exact map_add (L x) (f x) (g x)
      map_smul' := by intro r f; ext x; exact map_smul (L x) r (f x) }
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def act : C(X,E →L[ℝ] F) →L[ℝ] C(X,E) →L[ℝ] C(X,F) := by
  refine LinearMap.mkContinuous₂ (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    (E := C(X,E →L[ℝ] F)) (F := C(X,E)) (G := C(X,F)) actLinear 1 ?_
  intro L f
  rw [one_mul]
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  exact ((L x).le_opNorm (f x)).trans (mul_le_mul (L.norm_coe_le_norm x)
    (f.norm_coe_le_norm x) (norm_nonneg (f x)) (norm_nonneg L))

lemma act_eq (L : C(X,E →L[ℝ] F)) (u : C(X,E)) (x : X) :
  act L u x = L x (u x) := rfl

end
end PolarHeat.Geometry
