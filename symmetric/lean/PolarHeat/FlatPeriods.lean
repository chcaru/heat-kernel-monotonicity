/-
Periods form a lattice subgroup on the flat. A tangent vector reaching a point on the flat has the norm of a period translate.
-/
import PolarHeat.TwoPointConjugacy
import PolarHeat.MatrixTravel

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

def periods (h : M.Flat F) : Submodule ℤ F :=
  AddSubgroup.toIntSubmodule {
    carrier := {v : F | M.point v = M.o}
    zero_mem' := M.point_zero
    add_mem' := by
      intro v w hv hw
      change M.point (v+w : T) = M.o
      rw [M.point_add (h.abelian _ v.2 _ w.2),show M.point w = M.o from hw]
      exact hv
    neg_mem' := by
      intro v hv
      change M.point (-(v:T)) = M.o
      have he := (M.point_sub (v := 0) (w := v) (by simp [Commute,SemiconjBy])).mpr
        (M.point_zero.trans (show M.point v = M.o from hv).symm)
      rwa [zero_sub] at he }

theorem period_iff (v : F) : v ∈ M.periods h ↔ M.point v = M.o := Iff.rfl

theorem period_diff (v w : F) : v - w ∈ M.periods h ↔ M.point v = M.point w :=
  M.point_sub (h.abelian _ v.2 _ w.2)

theorem period_shift (v z : F) (hz : z ∈ M.periods h) : M.point (v-z : F) = M.point v :=
  (M.period_diff h _ _).mp (by rw [sub_right_comm,sub_self,zero_sub];exact (M.periods h).neg_mem hz)

variable [FiniteDimensional ℝ T]

theorem same_point (v : F) (w : T) (he : M.point v = M.point w) :
    ∃ z ∈ M.periods h, ‖v-z‖ = ‖w‖ := by
  obtain ⟨D,hw,hd⟩ := M.flat_through w
  obtain ⟨U,hu,hy,hm⟩ := M.common_flat h hd (M.travel_mem v) (M.travel_mem w) he
    (fun _ hb => M.travel_commute (h.abelian _ v.2 _ hb))
    (fun _ hb => M.travel_commute (hd.abelian _ hw _ hb))
  let b : F := ⟨M.action U w,hm w hw⟩
  refine ⟨v-b,(M.period_diff h v b).mpr ?_,?_⟩
  · change M.point v = M.point (M.action U w)
    rw [M.point_action hu,← he]
    exact hy.symm
  rw [sub_sub_cancel]
  exact M.action_norm hu w

end SymmetricPair
end
end PolarHeat
