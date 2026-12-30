/-
Opposite midpoint branches have exactly equal values and second spatial derivatives by geodesic symmetry.
-/
import PolarHeat.SheetJets
import PolarHeat.PullSource

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

variable {J : ℝ → V → ℝ}

lemma opposite {F : V → ℝ} (he : Function.Even F) (hs : ContDiff ℝ 2 F)
    (z u v : V) :
    F (mid z - z) = F (mid z) ∧
    second (fun w => F (w-z)) (mid z) u v = second F (mid z) u v := by
  have hx : mid z - z = -(mid z) := by unfold mid;module
  refine ⟨hx ▸ he _,?_⟩
  rw [translate_second hs,hx]
  let T := LinearIsometryEquiv.neg ℝ (E := V)
  have ht : F ∘ T = F := funext he
  have hh := pull_hessian T hs (mid z) u v
  rw [ht] at hh
  change second F (mid z) u v = second F (-(mid z)) (-u) (-v) at hh
  simpa [second] using hh.symm

end Bisector
end
end PolarHeat
