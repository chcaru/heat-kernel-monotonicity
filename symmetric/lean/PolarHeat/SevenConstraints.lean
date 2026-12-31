/-
Both auxiliary operators commute with every member of the Lie algebra.
-/
import PolarHeat.SevenComplexStructure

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

lemma anti_gen (g : Diagram 1 a) {A : M a} (h : Generates a A) :
    Commute (anti (twist a)) A := by
  cases h with
  | torus t => exact anti_imag (twist_diag g t)
  | first x hx =>
    apply anti_real
    rw [Matrix.mul_add,Matrix.add_mul,twist_jump g hx,twist_jump g (root_neg hx),neg_neg,add_comm]
  | second x hx =>
    apply anti_imag
    rw [Matrix.mul_sub,Matrix.sub_mul,twist_jump g hx,twist_jump g (root_neg hx),neg_neg,neg_sub]

theorem constraints (g : Diagram 1 a) {A : M a} (h : A ∈ alg a) :
    Commute (complexI (Node a)) A ∧ Commute (anti (twist a)) A := by
  induction h using Submodule.span_induction with
  | mem B h =>
    refine ⟨?_,anti_gen g h⟩
    cases h with
    | torus t => exact I_imag _
    | first _ _ => exact I_real _
    | second _ _ => exact I_imag _
  | zero => exact ⟨Commute.zero_right _,Commute.zero_right _⟩
  | add _ _ _ _ h k => exact ⟨h.1.add_right k.1,h.2.add_right k.2⟩
  | smul c _ _ h => exact ⟨h.1.smul_right c,h.2.smul_right c⟩

end
end PolarHeat.Seven
