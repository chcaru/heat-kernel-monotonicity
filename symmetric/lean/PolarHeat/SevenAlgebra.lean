/-
The real span of the toral generators and the two-vectors for the signed roots.
-/
import PolarHeat.SevenToralAction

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

inductive Generates (a : Fin 7 → V) : M a → Prop
  | torus (t : V) : Generates a (H a t)
  | first (x : V) (h : x ∈ roots a) : Generates a (P a x)
  | second (x : V) (h : x ∈ roots a) : Generates a (Q a x)

def alg (a : Fin 7 → V) := Submodule.span ℝ {A | Generates a A}

lemma H_mem (a : Fin 7 → V) (t) : H a t ∈ alg a :=
  Submodule.subset_span (Generates.torus t)

lemma P_mem (h : x ∈ roots a) : P a x ∈ alg a :=
  Submodule.subset_span (Generates.first x h)

lemma Q_mem (h : x ∈ roots a) : Q a x ∈ alg a :=
  Submodule.subset_span (Generates.second x h)

lemma alg_skew (g : Diagram 1 a) : alg a ≤ skew (Index a) := by
  refine Submodule.span_le.mpr ?_
  intro A h
  cases h with
  | torus t => exact H_skew a t
  | first _ h => exact P_skew g h
  | second _ h => exact Q_skew g h

end
end PolarHeat.Seven
