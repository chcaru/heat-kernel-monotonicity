/-
A partition of the flat and its associated tangent directions.
-/
import PolarHeat.RootInfinitesimal
import PolarHeat.RootResolution

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

/-- Every restricted root lies on one side of the orthogonal sum. -/
def Partition (S : Submodule ℝ F) : Prop :=
  ∀ i, M.weight h i ∈ S ∨ M.weight h i ∈ Sᗮ

theorem swap (p : M.Partition h S) : M.Partition h Sᗮ := by
  intro i
  rw [orthogonal_orthogonal]
  exact (p i).symm

/-- Tangent vectors commuting with, and normal to, the opposite flat directions. -/
def side (S : Submodule ℝ F) : Submodule ℝ T where
  carrier := {v | ∀ y : F, y ∈ Sᗮ → ⟪(y:T),v⟫ = 0 ∧ Commute (M.P y) (M.P v)}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv y hy
    exact ⟨by rw [inner_add_right,(hu y hy).1,(hv y hy).1,add_zero],
      by rw [map_add]; exact (hu y hy).2.add_right (hv y hy).2⟩
  smul_mem' := by
    intro r v hv y hy
    exact ⟨by rw [real_inner_smul_right,(hv y hy).1,mul_zero],
      by rw [map_smul]; exact (hv y hy).2.smul_right r⟩

include h in
theorem side_axis : (x:T) ∈ M.side S ↔ x ∈ S := by
  constructor
  · intro hx
    have hs : x ∈ Sᗮᗮ := fun y hy => (hx y hy).1
    rwa [orthogonal_orthogonal] at hs
  intro hx y hy
  exact ⟨(real_inner_comm x y).trans (hy x hx),h.abelian _ y.2 _ x.2⟩

theorem side_root (hi : M.weight h i ∈ S) : M.joint i.1 ≤ M.side S := by
  intro z hz y hy
  exact ⟨((M.orthogonal h).isOrtho (Ne.symm i.2.1)).inner_eq
    (by rw [M.joint_zero h]; exact y.2) hz,M.root_commute h i hz _ (hy _ hi)⟩

end SymmetricPair
end
end PolarHeat
