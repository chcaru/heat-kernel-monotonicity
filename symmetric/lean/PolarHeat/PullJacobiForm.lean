/-
Equality of the entire normal metric form after reindexing and changing root signs.
-/
import PolarHeat.PullJacobiFrame

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace JacobiFrame.RootMatch

open PDE Module
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
    {A : V ≃ₗᵢ[ℝ] W} (r : RootMatch Q P A) (J : JacobiFrame P)

theorem pullForm (u : V) (z : J.E) : (r.pullFrame J).form u z = J.form (A u) z := by
  unfold JacobiFrame.form
  change ‖(J.axis.comp A.toLinearIsometry).toLinearMap.range.starProjection z‖^2 +
      ∑ i, sinc (π * ⟪(Q i).a,u⟫)^2 * ‖(J.root (r.index i)).starProjection z‖^2 = _
  rw [axis_range J]
  congr 1
  refine Fintype.sum_equiv r.index _ _ (fun i => ?_)
  rw [← A.inner_map_map (Q i).a u]
  rcases r.sign i with he | he
  · rw [he]
  rw [he,inner_neg_left,mul_neg,Real.sinc_neg]

end JacobiFrame.RootMatch
end
end PolarHeat
