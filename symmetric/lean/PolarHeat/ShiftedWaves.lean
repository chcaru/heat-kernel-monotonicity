/-
A real phase parameter gives the real and imaginary parts of the exponential orbit sums.
-/
import PolarHeat.PositivePolynomial
import PolarHeat.CosineTrace

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

variable {θ : ℝ}

def tone (θ : ℝ) (u x : V) := Real.cos (2 * π * ⟪u,x⟫ - θ)
def evaluate (A : Functional V) (θ : ℝ) (x : V) := A (fun u => tone θ u x)

lemma PositiveSum.smooth (h : PositiveSum R S A) {f : V → V → ℝ}
    (hf : ∀ v, ContDiff ℝ ∞ (f v)) : ContDiff ℝ ∞ (fun x => A (fun v => f v x)) := by
  induction h with
  | zero => exact contDiff_const
  | basic hx =>
    exact contDiff_const.mul (ContDiff.sum fun i _ => hf _)
  | add _ _ i j => exact i.add j
  | scale t _ _ i => exact contDiff_const.mul i

lemma PositiveSum.derivative (h : PositiveSum R S A) {f : V → ℝ → ℝ}
    (hf : ∀ v, HasDerivAt (f v) (g v) 0) :
    HasDerivAt (fun x => A (fun v => f v x)) (A g) 0 := by
  induction h with
  | zero => exact hasDerivAt_const _ _
  | @basic u hx =>
    exact (HasDerivAt.fun_sum (A := fun k : group R => f (k.val u))
      (u := univ) (A' := fun k => g (k.val u)) (fun k _ => hf (k.val u))).const_mul _
  | add _ _ i j => exact i.add j
  | scale t _ _ i => exact i.const_mul t

lemma tone_smooth (θ : ℝ) (u : V) : ContDiff ℝ ∞ (tone θ u) :=
  ((contDiff_const.mul (innerSL ℝ u).contDiff).sub contDiff_const).cos

lemma PositiveSum.eval_smooth (h : PositiveSum R S A) (θ : ℝ) :
    ContDiff ℝ ∞ (evaluate A θ) :=
  h.smooth (tone_smooth θ)

end
end PolarHeat.Harmonic
