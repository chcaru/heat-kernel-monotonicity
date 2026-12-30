/-
Orthogonal projections onto finite-dimensional levels with dense sum in a closed subspace.
-/
import PolarHeat.PolarTotality

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

/-- Orthogonal finite-dimensional levels with dense algebraic sum in J. -/
structure Diagonal (J : Submodule ℂ H) (S : ℝ → Submodule ℂ H) : Prop where
  finite : ∀ t, FiniteDimensional ℂ (S t)
  orthogonal : ∀ {s t : ℝ} {x y : H}, x ∈ S s → y ∈ S t → s ≠ t → ⟪x,y⟫_ℂ = 0
  total : (⨆ t, S t).topologicalClosure = J

namespace Diagonal
variable (d : Diagonal J S)
include d

lemma sub (t : ℝ) : S t ≤ J := by
  rw [← d.total]
  exact (le_iSup _ t).trans (Submodule.le_topologicalClosure _)

lemma closed : IsClosed (J : Set H) := by
  rw [← d.total]
  exact Submodule.isClosed_topologicalClosure _

def part (x : H) (t : ℝ) : H :=
  letI := d.finite t
  (S t).starProjection x

lemma part_mem (x : H) (t : ℝ) : d.part x t ∈ S t := by
  letI := d.finite t
  exact ((S t).orthogonalProjectionOnto x).property

lemma part_inner (x : H) (hu : u ∈ S t) : ⟪u,d.part x t⟫_ℂ = ⟪u,x⟫_ℂ := by
  letI := d.finite t
  have h := ((S t).mem_orthogonal _).mp
    (Submodule.sub_starProjection_mem_orthogonal x) u hu
  rw [inner_sub_right] at h
  exact (sub_eq_zero.mp h).symm

lemma ortho : OrthogonalFamily ℂ (fun t => S t) (fun t => (S t).subtypeₗᵢ) :=
  fun _ _ he u v => d.orthogonal u.property v.property he

end Diagonal

end
end PolarHeat.Harmonic
