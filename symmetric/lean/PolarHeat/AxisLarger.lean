/-
Rank-three multiplicity rigidity whenever the short root space is strictly larger than the mixed root space.
-/
import PolarHeat.AxisString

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

variable [FiniteDimensional ℝ T]
set_option maxHeartbeats 600000 in
include hr gap hx hy hz hxy hxz hyz in
theorem axis_larger (h : M.Flat F) {m s : ℝ} (hm : 0 < m) (hs : m < s)
    (ra : (finrank ℝ (M.rootSpace (X+Z)) : ℝ) = m)
    (rb : (finrank ℝ (M.rootSpace Z) : ℝ) = s)
    (rc : (finrank ℝ (M.rootSpace (X+Y)) : ℝ) = m)
    (rx : (finrank ℝ (M.rootSpace X) : ℝ) = s) : m = 1 := by
  have ha : 0 < finrank ℝ (M.rootSpace (X+Z)) := by exact_mod_cast ra.symm ▸ hm
  have hb : 0 < finrank ℝ (M.rootSpace Z) := by
    have e : (0:ℝ) < finrank ℝ (M.rootSpace Z) := by linarith
    exact_mod_cast e
  have hc : 0 < finrank ℝ (M.rootSpace (X+Y)) := by exact_mod_cast rc.symm ▸ hm
  by_cases hc' : finrank ℝ (M.rootSpace (X+Y)) = 1
  · rw [← rc,hc',Nat.cast_one]
  have g : M.StringStep (X+Y) ((X+Z)-Z) := by
    rw [add_sub_cancel_right,add_comm X Y]
    exact M.axis_string hr gap hy hx (by rw [real_inner_comm,hxy])
  have he : ⟪X+Y-((X+Z)-Z),X+Y⟫ ≠ 0 := by
    rw [add_sub_cancel_right,add_sub_cancel_left,inner_add_right,real_inner_comm X,
      hxy,real_inner_self_eq_norm_sq,hy,zero_add]
    exact hr.ne'
  have hp : ‖X+Y‖^2 = 2*r := by rw [norm_add_sq_real,hxy,hx,hy];ring
  have ho : ⟪X+Y,Z⟫ = 0 := by rw [inner_add_left,hxz,hyz,add_zero]
  have le := (M.axis_string hr gap hx hz hxz).comparison h g he
    (gap _ (by rw [add_sub_cancel_right,norm_add_sq_real,real_inner_self_eq_norm_sq,hx];linarith))
    (gap _ (by rw [norm_add_sq_real,hp,hz,ho];linarith))
    (gap _ (by rw [norm_sub_sq_real,hp,hz,ho];linarith)) ha hb (by omega)
  rw [add_sub_cancel_right] at le
  have l : (finrank ℝ (M.rootSpace X) : ℝ) ≤ finrank ℝ (M.rootSpace (X+Z)) :=
    Nat.cast_le.mpr le
  linarith
end SymmetricPair
end
end PolarHeat
