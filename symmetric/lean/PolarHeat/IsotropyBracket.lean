/-
The stabilizer derivative acts on tangent translations by the Lie bracket and is skew in the intrinsic metric.
-/
import PolarHeat.IsotropyAction

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem bracket_mem (v w : T) : ⁅M.P v,M.P w⁆ ∈ M.k := by
  have hm := M.bracket (M.mem v) (M.mem w)
  refine ⟨hm,(M.even hm).mpr ?_⟩
  rw [commute_iff_eq,mul_sub,sub_mul,← mul_assoc,← mul_assoc M.S,M.anti,M.anti,
    neg_mul,neg_mul,mul_assoc _ M.S,mul_assoc _ M.S,M.anti,M.anti,mul_neg,mul_neg,
    neg_neg,neg_neg,mul_assoc,mul_assoc (M.P w)]

def ad (A : H →L[ℝ] H) : T →L[ℝ] T :=
  M.project.comp (((ContinuousLinearMap.mul ℝ _) A -
    (ContinuousLinearMap.mul ℝ _).flip A).comp M.P)

theorem ad_eq (A : H →L[ℝ] H) (v : T) : M.ad A v = M.project ⁅A,M.P v⁆ := rfl

theorem P_ad (ha : A ∈ M.k) (v : T) : M.P (M.ad A v) = ⁅A,M.P v⁆ := by
  have hs := ((M.even ha.1).mp ha.2).eq
  rw [M.ad_eq,Ring.lie_def]
  apply M.P_project (M.bracket ha.1 (M.mem v))
  rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc M.S,← hs,M.anti,mul_assoc A,
    M.anti,mul_neg,neg_mul,mul_assoc (M.P v),← hs,neg_sub_neg,neg_sub,mul_assoc,mul_assoc]

theorem d_action (ha : A ∈ M.k) (v : T) :
    HasDerivAt (fun t => M.action (flow A t) v) (M.ad A v) 0 := by
  have hd : HasDerivAt (fun t => flow A t * M.P v * flow A (-t)) ⁅A,M.P v⁆ 0 := by
    simpa [Pi.mul_def,sub_eq_add_neg,Ring.lie_def] using
      ((init A).mul_const (M.P v)).mul (neg_init A)
  have he : (fun t => M.action (flow A t) v) =
      M.project ∘ (fun t => flow A t * M.P v * flow A (-t)) := by
    funext t
    rw [Function.comp_apply,← M.inverse_flow ha.1]
    rfl
  rw [he,M.ad_eq]
  exact M.project.hasFDerivAt.comp_hasDerivAt _ hd

theorem ad_skew (ha : A ∈ M.k) (v w : T) :
    ⟪v,M.ad A w⟫ + ⟪M.ad A v,w⟫ = 0 := by
  have hd := (M.d_action ha v).inner ℝ (M.d_action ha w)
  have he : (fun t => ⟪M.action (flow A t) v,M.action (flow A t) w⟫) =
      fun _ => ⟪v,w⟫ := funext (fun t => M.action_inner (M.K_path ha t) v w)
  rw [he] at hd
  simpa only [start,M.action_one] using hd.unique (hasDerivAt_const 0 ⟪v,w⟫)

end SymmetricPair
end
end PolarHeat
