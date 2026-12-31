/-
Transport a full orthogonal Jacobi frame through a signed isometry of the roots.
-/
import PolarHeat.MatchedRoots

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

theorem axis_range :
    (J.axis.comp A.toLinearIsometry).toLinearMap.range = J.axis.toLinearMap.range := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨A v,rfl⟩
  rintro ⟨v,rfl⟩
  obtain ⟨u,rfl⟩ := A.surjective v
  exact ⟨u,rfl⟩

def pullFrame : JacobiFrame Q where
  E := J.E
  axis := J.axis.comp A.toLinearIsometry
  root i := J.root (r.index i)
  rank i := (J.rank (r.index i)).trans (r.mult i).symm
  resolve w := by
    rw [axis_range J,J.resolve w]
    exact congrArg (_ + ·) (Fintype.sum_equiv r.index _ _ (fun _ => rfl)).symm

end JacobiFrame.RootMatch
end
end PolarHeat
