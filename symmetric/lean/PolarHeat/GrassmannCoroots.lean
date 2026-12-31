/-
The coroot lattice is the even-sum lattice, and the two sheet labels are represented by zero and one coordinate vector.
-/
import PolarHeat.GrassmannRootLinks
import PolarHeat.SignedCoroots
import PolarHeat.SignedCases

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

theorem lattice (hs : 0 < s) :
    corootSpan (factors s) = even (axis s) := by
  simpa [ClassicalType.base] using (family hs).lattice (simple hs)

def reps (s : ℕ) (b : Bool) : plane s := if b then axis s 0 else 0

theorem sheets (hs : 0 < s) :
    Transversal (cube (axis s)) (corootSpan (factors s)) (reps s) := by
  rw [lattice hs]
  have h := (chart s).unit_out 0
  refine ⟨even_le _,?_,?_,?_⟩
  · intro b
    cases b
    · exact Submodule.zero_mem _
    exact unit_mem _ _
  · intro z hz
    rw [cube_eq _ 0] at hz
    rcases parity (double_mem _ _) hz with t|t
    · exact ⟨false,by simpa [reps]⟩
    exact ⟨true,t⟩
  intro a b e
  cases a <;> cases b <;> simp [reps,h] at e ⊢

theorem negative (_hs : 0 < s) :
    ¬ClassicalType.Listed (axis s) s 0 (even (axis s)) := by
  have h : even (axis s) ≠ cube (axis s) := by
    intro e
    apply (chart s).unit_out 0
    rw [e]
    exact unit_mem _ _
  simp [ClassicalType.Listed,h]

end Flat

end
end PolarHeat.ThreePlane
