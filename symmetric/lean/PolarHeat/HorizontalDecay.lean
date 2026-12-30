/-
Horizontal differentiation preserves the entire family of Gaussian estimates.
-/
import PolarHeat.HorizontalDerivative
import PolarHeat.FastEvaluation

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

open Stencil
variable {U : Set E} {Y : Type} {D : Y → E → ℝ} {K : ℝ → Y → E → ℝ}

theorem fast_covariant (k : Fast U D K) (ho : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hp : ∀ x ∈ U, Positive (g x)) (n : ℕ) :
    Fast (Prod.fst ⁻¹' U : Set (Args E n)) (fun y => D y ∘ Prod.fst)
      (fun t y => covariant g (K t y) n) := by
  have hi (m : ℕ) : IsOpen (Prod.fst ⁻¹' U : Set (Args E m)) := ho.preimage continuous_fst
  induction n with
  | zero => exact k.comp ho (hi 0) contDiff_fst.contDiffOn (fun _ hx => hx)
  | succ n ih =>
    have h₁ : ContDiffOn ℝ ∞ (tail (n := n) (E := E)) (Prod.fst ⁻¹' U) :=
      fun q _ => (smooth_tail q).contDiffWithinAt
    have h₂ : ContDiffOn ℝ ∞ (horizontal (n := n) g) (Prod.fst ⁻¹' U) :=
      fun q hq => (smooth_horizontal q (hg.contDiffAt (ho.mem_nhds hq))
        (hp _ hq)).contDiffWithinAt
    exact (((ih.next (hi n)).comp (hi n) (hi (n+1)) h₁
      (fun _ hx => hx)).apply (hi (n+1)) h₂)

end Tensor
end
end PolarHeat.Geometry
