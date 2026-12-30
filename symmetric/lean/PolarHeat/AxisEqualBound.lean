/-
Equal short and long multiplicities in the reduced system are at most two.
-/
import PolarHeat.RootMirrorBound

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
    (hx : ‖X‖^2 = r) (hy : ‖Y‖^2 = r)
    (hxy : ⟪X,Y⟫ = 0)

variable [FiniteDimensional ℝ T]

include hr gap hx hy hxy in
theorem axis_equal_bound (h : M.Flat F)
    (hp : finrank ℝ (M.rootSpace (X+Y)) = finrank ℝ (M.rootSpace X))
    (hm : finrank ℝ (M.rootSpace (X-Y)) = finrank ℝ (M.rootSpace X))
    (h₁ : 0 < finrank ℝ (M.rootSpace X)) (h₂ : 0 < finrank ℝ (M.rootSpace Y)) :
    finrank ℝ (M.rootSpace (X+Y)) ≤ 2 := by
  let E := stdOrthonormalBasis ℝ (M.rootSpace Y)
  let i : Fin (finrank ℝ (M.rootSpace Y)) := ⟨0,h₂⟩
  let v := (E i : T)
  have hv : v ∈ M.rootSpace Y := (E i).property
  have hn : ‖v‖ = 1 := E.orthonormal.1 i
  have hb := M.axis_string hr gap hy hx (by rw [real_inner_comm,hxy])
  rw [add_comm Y X] at hb
  have hY : Y ≠ 0 := fun e => by simp [e] at hy; linarith
  have hg := gap (Y+Y) (by rw [norm_add_sq_real,real_inner_self_eq_norm_sq,hy];linarith)
  refine hb.mirror_bound h ?_ (c := X-Y) ?_ ?_ ?_ (M.turn_mem Y v) ?_ ?_ h₁
  · rw [add_sub_cancel_left,inner_add_right,real_inner_comm X,hxy,real_inner_self_eq_norm_sq,hy]
    linarith
  · intro e
    have := norm_sub_sq_real X Y
    rw [e,norm_zero,hx,hy,hxy] at this
    linarith
  · apply gap
    rw [show X + Y + (X-Y) = X+X by abel,norm_add_sq_real,real_inner_self_eq_norm_sq,hx]
    linarith
  · rwa [show X+Y-(X-Y) = Y+Y by abel]
  · intro u hu
    apply M.action_reverse (M.gen_mem ..) (norm_pos_iff.mpr hY)
    rw [hy]
    exact M.axis_square hr gap hx hy hxy h hv hn hp hm hu
  exact fun _ hu => M.turn_transfer h hY hv hn hg hxy hu

end SymmetricPair
end
end PolarHeat
