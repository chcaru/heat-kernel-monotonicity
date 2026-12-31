/-
The proposed Lie algebra of real skew matrices is closed under every commutator.
-/
import PolarHeat.SevenBracketSpan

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

lemma generated (g : Diagram 1 a) {A B : M a} (h : Generates a A) (b : Generates a B) :
    ⁅A,B⁆ ∈ alg a := by
  cases h with
  | torus t =>
    cases b with
    | torus u => rw [H_H]; exact (alg a).zero_mem
    | first u hu => rw [H_P]; exact (alg a).smul_mem _ (Q_mem hu)
    | second u hu => rw [H_Q]; exact (alg a).neg_mem ((alg a).smul_mem _ (P_mem hu))
  | first x hx =>
    cases b with
    | torus u => rw [Bracket.flip,H_P]; exact (alg a).neg_mem ((alg a).smul_mem _ (Q_mem hx))
    | first y hy => exact P_P g hx hy
    | second y hy => exact P_Q g hx hy
  | second x hx =>
    cases b with
    | torus u => rw [Bracket.flip,H_Q,neg_neg]; exact (alg a).smul_mem _ (P_mem hx)
    | first y hy => rw [Bracket.flip]; exact (alg a).neg_mem (P_Q g hy hx)
    | second y hy => exact Q_Q g hx hy

theorem closed_bracket (g : Diagram 1 a) {A B : M a} (h : A ∈ alg a) (b : B ∈ alg a) :
    ⁅A,B⁆ ∈ alg a := by
  induction h using Submodule.span_induction with
  | zero => rw [Bracket.zero_left]; exact (alg a).zero_mem
  | add _ _ _ _ f e => rw [Bracket.add_left]; exact (alg a).add_mem f e
  | smul c _ _ f => rw [Bracket.smul_left]; exact (alg a).smul_mem c f
  | mem A ha =>
    induction b using Submodule.span_induction with
    | mem _ hb => exact generated g ha hb
    | zero => rw [Bracket.zero_right]; exact (alg a).zero_mem
    | add _ _ _ _ f e => rw [Bracket.add_right]; exact (alg a).add_mem f e
    | smul c _ _ f => rw [Bracket.smul_right]; exact (alg a).smul_mem c f

end
end PolarHeat.Seven
