/-
Long roots sharing an index form a two-step string with the difference as its next root.
-/
import PolarHeat.MixedThirdAxis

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s)
include d

lemma triangle_dot (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⟪X j+X k,X i+X k⟫ = r := by
  rw [inner_add_left,inner_add_right,inner_add_right,d.ortho hij.symm,d.ortho hjk,
    d.ortho hik.symm,real_inner_self_eq_norm_sq,d.size]
  ring

lemma triangle_string (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    M.StringStep (X i+X k) (X j+X k) := by
  have ha := d.plus_size hik
  have hb := d.plus_size hjk
  have hc := d.triangle_dot hij hik hjk
  have h₀ {v : F} (h : ‖v‖^2 = 2*r) : v ≠ 0 := by
    intro he
    rw [he,norm_zero] at h
    linarith [d.pos]
  refine ⟨h₀ ha,h₀ hb,h₀ ?_,d.gap _ ?_,d.gap _ ?_,d.gap _ ?_,hc.trans_ne d.pos.ne'⟩
  · rw [add_sub_add_right_eq_sub,d.minus_size hij]
  · rw [norm_add_sq_real,real_inner_comm,hc,ha,hb]
    linarith [d.pos]
  · rw [norm_add_sq_real,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_comm (X j+X k),hc,ha,hb]
    linarith [d.pos]
  rw [norm_add_sq_real,real_inner_self_eq_norm_sq,ha]
  linarith [d.pos]

end ThreeAxes

end SymmetricPair
end
end PolarHeat
