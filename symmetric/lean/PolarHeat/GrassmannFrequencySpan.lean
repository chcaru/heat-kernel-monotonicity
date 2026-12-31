/-
No residual subspace. The axis and root generators span all horizontal matrices.
-/
import PolarHeat.GrassmannFrequencyRanks

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

def j (s : ℕ) := (plane s).subtypeₗᵢ

theorem spans (s : ℕ) (T : Submodule ℝ (odd s)) (hj : ∀ x, j s x ∈ T)
    (ht : ∀ l, spaces s l ≤ T) : T = ⊤ := by
  have hunit (p : Row s) (i : Fin 3) : basisVector p i ∈ T := by
    rcases p with a|a
    · rcases lt_trichotomy a i with h|h|h
      · exact (pairs ht h).1
      · subst a
        exact (Submodule.smul_mem_iff T (by positivity : 2*π ≠ 0)).mp (hj (axis s i))
      exact (pairs ht h).2
    exact mem_short ht i a
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨X,rfl⟩ := (embed s).surjective v
  induction X using Matrix.induction_on with
  | h_add X Y hx hy => rw [map_add];exact T.add_mem hx hy
  | h_std_basis p i a =>
    have hu := T.smul_mem a (hunit p i)
    unfold basisVector at hu
    rwa [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] at hu

end Flat

end
end PolarHeat.ThreePlane
