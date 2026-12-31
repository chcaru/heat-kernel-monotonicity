/-
The ordinary covariant derivative rule in terms of a metric torsion-free Mathlib connection.
-/
import PolarHeat.TensorSectionDerivative
import PolarHeat.LeviUniqueness
import PolarHeat.CovariantRecursion

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable {f : X → ℝ} {n : ℕ}
    {V : Fin n → (x : X) → TangentSpace 𝓘(ℝ,E) x}

open Function

set_option maxHeartbeats 600000 in
theorem IsLevi.tensor_rule (hc : IsLevi C) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hv : ∀ i, FieldAt (V i) p) (a : TangentSpace 𝓘(ℝ,E) p) :
    tensor f p (Fin.cons a (fun i => V i p)) =
      mvfderiv 𝓘(ℝ,E) (fun y => tensor f y (fun i => V i y)) p a -
        ∑ i, tensor f p (update (fun j => V j p) i (C (V i) p a)) := by
  have hd := covariant_rule (V:=fun i => coord p (V i)) (scalar_reg hf p)
    (fun i => diff (hv i)) (a : E)
  have he := (tensor_derivative hf hv).2
  simp only [at_center] at hd
  rw [mvfderiv,he]
  refine hd.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc.unique (hv i),cov_apply]
  rfl

end Levi
end
end PolarHeat.Riemann
