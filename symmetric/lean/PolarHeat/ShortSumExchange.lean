/-
The mixed sum interchanges its two short spaces, with either choice of signs.
-/
import PolarHeat.ShortExchange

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

theorem sum_exchange (h : M.Flat F) (hp : 0 < r)
    (gap : ∀ z : F, 2*r < ‖z‖^2 → M.Missing z)
    (ha : ‖a‖^2 = r) (hb : ‖b‖^2 = r) (he : ⟪a,b⟫ = 0)
    (hu : u ∈ M.rootSpace (a+b)) (hn : ‖u‖^2*r = 2) : M.Exchange (a+b) a b u := by
  have hr := M.axis_string hp gap ha hb he
  have hl := M.axis_string hp gap hb ha (by rw [real_inner_comm,he])
  rw [add_comm b a] at hl
  refine ⟨fun v hv => ?_,fun v hv => ?_,fun v hv => hl.spin_square h hu hv ?_,
    fun v hv => hr.spin_square h hu hv ?_⟩
  · simpa only [add_sub_cancel_left] using hl.into hu hv
  · simpa only [add_sub_cancel_right] using hr.into hu hv
  · rwa [inner_add_right,real_inner_self_eq_norm_sq,he,add_zero,ha]
  rwa [inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm a,he,zero_add,hb]

end SymmetricPair
end
end PolarHeat
