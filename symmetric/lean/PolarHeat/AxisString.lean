/-
Two-step strings over orthogonal axes and a frequency cutoff.
-/
import PolarHeat.RootRankComparison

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

variable {r : ℝ} {X Y Z : F} (hr : 0 < r)
    (gap : ∀ v : F, 2*r < ‖v‖^2 → M.Missing v)
    (hx : ‖X‖^2 = r) (hy : ‖Y‖^2 = r) (hz : ‖Z‖^2 = r)
    (hxy : ⟪X,Y⟫ = 0) (hxz : ⟪X,Z⟫ = 0) (hyz : ⟪Y,Z⟫ = 0)

include hr gap hx hy hxy in
theorem axis_string : M.StringStep (X+Y) Y := by
  have hp : ‖X+Y‖^2 = 2*r := by rw [norm_add_sq_real,hxy,hx,hy];ring
  have ha : ⟪X+Y,X⟫ = r := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm X,hxy,hx,add_zero]
  have hb : ⟪X+Y,Y⟫ = r := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hxy,hy,zero_add]
  have ne {v : F} (h : 0 < ‖v‖^2) : v ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨ne (by linarith),ne (by linarith),?_,gap _ ?_,gap _ ?_,gap _ ?_,?_⟩
  · rw [add_sub_cancel_right]
    exact ne (by linarith)
  · rw [norm_add_sq_real,hp,hb,hy];linarith
  · rw [add_sub_cancel_right,norm_add_sq_real,hp,ha,hx];linarith
  · rw [norm_add_sq_real,real_inner_self_eq_norm_sq,hp];linarith
  · rw [real_inner_comm,hb]
    exact hr.ne'
end SymmetricPair
end
end PolarHeat
