/-
Rotations fixing complementary directions form a compact subgroup containing all mixed flows with one leg in the summand.
-/
import PolarHeat.SideSummand
import PolarHeat.IsotropyMaximum

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Submodule

def supported (D : Submodule ℝ T) : M.Isotropy where
  carrier := {U | U ∈ M.K ∧ ∀ w ∈ Dᗮ, M.action U w = w}
  subset := fun _ h => h.1
  compact := M.K_compact.inter_right (by
    change IsClosed {U | ∀ w ∈ Dᗮ, M.action U w = w}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_eq (M.continuous_action w) continuous_const)
  one := ⟨M.K_one,fun w _ => M.action_one w⟩
  mul := by
    rintro U V ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨M.K_mul hu hv,fun w hw => by rw [M.action_mul hu hv,hv' w hw,hu' w hw]⟩
  inv := by
    rintro U ⟨hu,he⟩
    exact ⟨M.K_inv hu,fun w hw => (congrArg (M.action (star U)) (he w hw)).symm.trans
      (M.fullK.undo hu w)⟩

variable {D : Submodule ℝ T}

theorem supported_mem [FiniteDimensional ℝ T] (hu : U ∈ (M.supported D).carrier)
    (hv : v ∈ D) : M.action U v ∈ D := orthogonal_invariant hu.1 hu.2 hv

theorem supported_flow [FiniteDimensional ℝ T] (s : M.Summand D) (hv : v ∈ D) (w : T) (t : ℝ) :
    flow ⁅M.P v,M.P w⁆ t ∈ (M.supported D).carrier := by
  have hu := M.K_path (M.bracket_mem v w) t
  refine ⟨hu,fun z hz => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show w ∈ D ⊔ Dᗮ from by
    rw [sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  have hc : Commute ⁅M.P v,M.P (a+b)⁆ (M.P z) := by
    have hi := s v hv z hz
    have hj := s a ha z hz
    rw [map_add,Ring.lie_def,mul_add,add_mul,(s v hv b hb).eq,add_sub_add_right_eq_sub]
    exact (hi.mul_left hj).sub_left (hj.mul_left hi)
  have hd : Commute (flow ⁅M.P v,M.P (a+b)⁆ t) (M.P z) := (hc.smul_left t).exp_left
  apply M.inj
  rw [M.P_action hu,hd.eq,mul_assoc,(M.unitary hu.1).1,mul_one]

end SymmetricPair
end
end PolarHeat
