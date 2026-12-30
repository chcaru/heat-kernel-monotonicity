/-
An integral coweight makes the endpoint slice the whole tangent space.
-/
import PolarHeat.AlcoveFolding
import PolarHeat.EndpointSlice
import PolarHeat.RootPlane
import PolarHeat.RootFrame

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set Module Harmonic
variable {F : Submodule ℝ T} [FiniteDimensional ℝ T] (h : M.Flat F)

open Harmonic.Alcove
variable {z : F}

include h in
theorem coweight_odd (hz : z ∈ coweights (M.roots h)) (i : M.Root F) (hv : v ∈ M.joint i.1) :
    v ∈ (Slice.endpoint h z).space := by
  obtain ⟨k,hk⟩ := hz i
  let a := ⟪M.weight h i,z⟫
  have hs : Real.sin a = 0 := by
    rw [show a = (k:ℝ)*Real.pi by
      rw [← hk,real_inner_comm,mul_comm,M.pairing],Real.sin_int_mul_pi]
  have hc : Real.cos a ≠ 0 := by
    have he := Real.sin_sq_add_cos_sq a
    rw [hs] at he
    intro h0
    simp [h0] at he
  have hp : ⁅M.P z,M.rotationGen h i v⁆ = -(a • M.P v) := by
    rw [Bracket.flip,M.generator_bracket h i hv z]
  have he := plane (M.root_bracket h i hv z) hp 1
  rw [← M.inverse_flow (M.mem z) 1,finish,one_mul,hs,zero_smul,add_zero] at he
  have hr : conj (M.travel z) (M.P v) = Real.cos a • M.P v := he
  have ho := congrArg (conj (M.travel z)) (M.anti v)
  rw [M.conj_prod (M.travel_mem z),conj_neg,M.conj_prod (M.travel_mem z),hr,
    mul_smul_comm,smul_mul_assoc,← smul_neg] at ho
  exact smul_right_injective _ hc ho

include h in
theorem coweight_full (hz : z ∈ coweights (M.roots h)) (v : T) :
    v ∈ (Slice.endpoint h z).space := by
  letI := @Fintype.ofFinite (M.Root F) (M.root_finite h)
  rw [M.projections h v]
  exact Submodule.add_mem _ ((Slice.endpoint h z).axis (F.starProjection_apply_mem v))
    (Submodule.sum_mem _ fun i _ => coweight_odd h hz i (Submodule.starProjection_apply_mem _ _))

end SymmetricPair
end
end PolarHeat
