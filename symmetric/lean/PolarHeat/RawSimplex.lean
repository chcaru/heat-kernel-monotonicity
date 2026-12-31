/-
Type A using only the support of the restricted roots, in arbitrary metric scale.
-/
import PolarHeat.UnweightedDifferences
import PolarHeat.ARootSpan

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

/-- All the differences in the regular simplex, with both signs. -/
def Differences (S : Set V) (ρ : ℝ) (p : Fin m → V) :=
  ∀ x, x ∈ S ↔ ∃ i j, i ≠ j ∧ x = TypeA.root ρ p i j

theorem reciprocal_simplex (d : TypeA.Frame ρ p) :
    Equiaxial ρ⁻¹ (1/m) (rescale ρ ∘ p) := by
  refine ⟨inv_pos.mpr d.pos,fun i j => ?_⟩
  change ⟪rescale ρ (p i),ρ⁻¹ • p j⟫ = _
  rw [real_inner_smul_right]
  exact congrArg (ρ⁻¹ * ·) (d.gram i j)

theorem difference_eq (i j : Fin m) :
    TypeA.root ρ p i j = (rescale ρ ∘ p) i - (rescale ρ ∘ p) j :=
  smul_sub _ _ _

omit [InnerProductSpace ℝ V] [Fintype ι] in
theorem root_or_zero (R : ι → Factor V) : RootTest (fun x => x = 0 ∨ x ∈ roots R) := by
  refine ⟨Or.inl rfl,fun x => ?_⟩
  rw [neg_eq_zero]
  exact or_congr_right ⟨fun h => by simpa using neg h,neg⟩

end
end PolarHeat.Dynkin
