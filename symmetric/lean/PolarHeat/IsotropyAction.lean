/-
The stabilizer acts continuously and orthogonally in the intrinsic metric on the odd space.
-/
import PolarHeat.PoleStabilizer

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

def action (U : H →L[ℝ] H) : T →L[ℝ] T :=
  M.project.comp (((ContinuousLinearMap.mul ℝ _).flip (star U)).comp
    (((ContinuousLinearMap.mul ℝ _) U).comp M.P))

theorem P_action (hu : U ∈ M.K) (v : T) :
    M.P (M.action U v) = U * M.P v * star U := by
  apply M.P_project (M.stable hu.1 (M.mem v))
  have hs := (M.natural hu.1 hu.2).eq
  have hi := (M.natural (M.K_inv hu).1 (M.K_inv hu).2).eq
  rw [← mul_assoc,← mul_assoc,← hs,mul_assoc U M.S,M.anti,mul_neg,neg_mul,
    ← mul_assoc,mul_assoc (U * M.P v),← hi]
  simp only [mul_assoc]

theorem action_one (v : T) : M.action 1 v = v := by
  apply M.inj
  rw [M.P_action M.K_one,star_one,one_mul,mul_one]

theorem action_mul (hu : U ∈ M.K) (hv : V ∈ M.K) (v : T) :
    M.action (U * V) v = M.action U (M.action V v) := by
  apply M.inj
  rw [M.P_action (M.K_mul hu hv),M.P_action hu,M.P_action hv,star_mul]
  simp only [mul_assoc]

theorem action_norm (hu : U ∈ M.K) (v : T) : ‖M.action U v‖ = ‖v‖ := by
  apply M.metric hu.1 hu.2
  rw [M.P_action hu,mul_apply_eq_comp,(M.K_inv hu).2]
  rfl

def rotate (hu : U ∈ M.K) : T ≃ₗᵢ[ℝ] T :=
  LinearIsometryEquiv.ofSurjective ⟨(M.action U).toLinearMap,M.action_norm hu⟩ (by
    intro v
    refine ⟨M.action (star U) v,?_⟩
    change M.action U (M.action (star U) v) = v
    rw [← M.action_mul hu (M.K_inv hu),(M.unitary hu.1).1,M.action_one])

theorem action_inner (hu : U ∈ M.K) (v w : T) :
    ⟪M.action U v,M.action U w⟫ = ⟪v,w⟫ :=
  (M.rotate hu).inner_map_map v w

theorem continuous_action (v : T) : Continuous (fun U => M.action U v) := by
  change Continuous (fun U => M.project (U * M.P v * star U))
  fun_prop

end SymmetricPair
end
end PolarHeat
