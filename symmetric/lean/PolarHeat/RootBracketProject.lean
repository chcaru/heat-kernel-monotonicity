/-
Resolve one of the two components of the short-root bracket by pairing against the mixed root space.
-/
import PolarHeat.RootStringSurjection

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r h

omit h in
theorem sum_pair (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b)
    (hy : y ∈ M.rootSpace (a-b)) :
    ⟪M.spin b v y - M.spin (a-b) y v,u⟫ = -2*⟪y,M.spin b v u⟫ := by
  have h₁ := M.spin_skew b v y u
  have h₂ := M.spin_skew (a-b) y v u
  have h₃ := M.spin_skew a u v y
  rw [← M.spin_swap r.left r.next hu hy r.beyond] at h₂
  rw [← M.spin_swap r.left r.right hu hv r.absent] at h₁ ⊢
  rw [real_inner_comm y] at h₃
  rw [inner_sub_left]
  linarith

omit h in
theorem sum_mem (hv : v ∈ M.rootSpace b) (hy : y ∈ M.rootSpace (a-b)) :
    M.spin b v y - M.spin (a-b) y v ∈ M.rootSpace a := by
  simpa only [add_sub_cancel] using M.sum_root r.right r.next hv hy

end StringStep
end SymmetricPair
end
end PolarHeat
