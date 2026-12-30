/-
Invariance of the radial operator under a change of coordinates, ordering and signs.
-/
import PolarHeat.PullSource
import PolarHeat.MatchedAxes

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Deck
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem operator {f : W → ℝ} (hf : ContDiff ℝ 2 f) (x : V) :
    radialOp Q (f ∘ A) x = radialOp P f (A x) := by
  have hd := hf.differentiable (by norm_num)
  unfold radialOp
  congr 1
  · simp only [pull_hessian A hf]
    exact trace_invariant (fderiv ℝ (fderiv ℝ f) (A x))
      ((stdOrthonormalBasis ℝ V).map A) (stdOrthonormalBasis ℝ W)
  refine Fintype.sum_equiv r.index _ _ (fun i => ?_)
  rw [r.mult,pull_gradient A hd]
  unfold Factor.phase
  rw [← A.inner_map_map (Q i).a x]
  rcases r.sign i with he|he
  · rw [he]
  rw [he,inner_neg_left,mul_neg,map_neg]
  simp only [cot_eq_cos_div_sin,cos_neg,sin_neg,div_neg]
  ring
end JacobiFrame.RootMatch
end
end PolarHeat
