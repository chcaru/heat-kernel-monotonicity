/-
Every maximal flat is stable under a summand projection. The cross Jacobi operators vanish.
-/
import PolarHeat.CommutingSummand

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

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

variable {F : Submodule ℝ T} (h : M.Flat F)

theorem Summand.cross_jac (hv : v ∈ D) (hw : w ∈ Dᗮ) (u : T) : M.jac v w u = 0 := by
  apply M.inj
  rw [M.P_jac,map_zero]
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show u ∈ D ⊔ Dᗮ from by
    rw [sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  have ha' := s a ha w hw
  have h₁ := s v hv w hw
  have h₂ := s v hv b hb
  have he : Commute (M.P v) ⁅M.P w,M.P b⁆ := by
    rw [Ring.lie_def]
    exact (h₁.mul_right h₂).sub_right (h₂.mul_right h₁)
  rw [map_add,Bracket.add_right,Ring.lie_def (M.P w) (M.P a),ha'.symm.eq,sub_self,zero_add,
    Ring.lie_def,he.symm.eq,sub_self]

include h in
theorem Summand.flat_part (hv : v ∈ D) (hw : w ∈ Dᗮ) (hx : v+w ∈ F) : v ∈ F := by
  apply h.central
  intro u hu
  have hc := h.abelian _ hx _ hu
  have he : M.jac v (v+w) u = 0 := by
    apply M.inj
    rw [M.P_jac,Ring.lie_def (M.P (v+w)) (M.P u),hc.eq,sub_self,Bracket.zero_left,map_zero]
  rw [M.jac_add_right,s.cross_jac hv hw,add_zero,M.jac_kernel] at he
  exact he

end SymmetricPair
end
end PolarHeat
