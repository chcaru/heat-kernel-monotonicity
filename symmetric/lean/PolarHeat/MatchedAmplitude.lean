/-
The scalar Jacobi amplitude and its logarithmic differential ignore ordering and signs.
-/
import PolarHeat.MatchedAxes
import PolarHeat.JacobiField
import PolarHeat.ThirdSlope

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

theorem amplitude (x : V) : amp P (A x) = amp Q x := by
  unfold amp logAmp
  congr 1
  symm
  refine Fintype.sum_equiv r.index _ _ (fun i => ?_)
  rw [r.mult,← A.inner_map_map (Q i).a]
  rcases r.sign i with he|he
  · rw [he]
  rw [he,inner_neg_left]
  simp [logFactor]

theorem slope (x v : V) : ampSlope P (A x) (A v) = ampSlope Q x v := by
  unfold ampSlope
  symm
  refine Fintype.sum_equiv r.index _ _ (fun i => ?_)
  rw [r.mult,← A.inner_map_map (Q i).a x,← A.inner_map_map (Q i).a v]
  rcases r.sign i with he|he
  · rw [he]
  rw [he,inner_neg_left,inner_neg_left,fSlope_neg]
  ring
end JacobiFrame.RootMatch
end
end PolarHeat
