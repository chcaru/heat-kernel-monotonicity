/-
The compact real algebra on the 56 complex weights is its own constrained normalizer.
-/
import PolarHeat.SevenCentralizer
import PolarHeat.ConstrainedNormalizer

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

theorem constrained (g : Diagram 1 a) : Constrained (alg a) (complexI (Node a)) (anti (twist a)) :=
  ⟨alg_skew g,closed_bracket g,constraints g,centralizer g⟩

theorem exact_normalizer (g : Diagram 1 a) {A : M a} (h : A ∈ skew (Index a))
    (u : Commute (complexI (Node a)) A) (v : Commute (anti (twist a)) A)
    (t : ∀ B ∈ alg a, ⁅A,B⁆ ∈ alg a) : A ∈ alg a :=
  (constrained g).recognize h u v t

end
end PolarHeat.Seven
