/-
The real dimension of each Lie algebra summand from the defining Casimir contraction.
-/
import ClassicalGroups.Block

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}


namespace Projection

variable {A : Op E} (h : Projection T A) {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : ι → Op E}

def pairForm (Z : Op E) : (↥T.lie) →ₗ[ℝ] ℝ where
  toFun y := traceForm Z y.val
  map_add' y z := by simp [traceForm,mul_add,add_div]
  map_smul' r y := by simp [traceForm,mul_div_assoc]

private theorem projector_trace {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {p : Submodule ℝ V} {f : V →ₗ[ℝ] V} (hf : LinearMap.IsProj p f) :
    (Module.finrank ℝ p : ℝ) = LinearMap.trace ℝ V f := hf.trace.symm

include h

set_option maxHeartbeats 600000 in
theorem dim_sum (hv : Axes T V) :
    (Module.finrank ℝ h.space : ℝ) = ∑ i, traceForm (V i) (A * V i * A) := by
  let u : ι → T.lie := fun i => ⟨V i,hv.tangent i⟩
  let f : ι → (↥T.lie) →ₗ[ℝ] ℝ := fun i => (pairForm (V i)).comp h.proj
  have he : h.proj = ∑ i, (f i).smulRight (u i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    apply Subtype.ext
    simp only [LinearMap.smulRight_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact (hv.complete _ (h.proj x).property).symm
  rw [projector_trace h.is_proj,he,map_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.trace_smulRight]
  rfl

set_option maxHeartbeats 600000 in
theorem dim_eq : 2 * (Module.finrank ℝ h.space : ℂ) = tr A * (tr A - T.sign) := by
  obtain ⟨d,V,hv⟩ := T.axes
  have he := congrArg Complex.ofReal (h.dim_sum hv)
  rw [Complex.ofReal_natCast,Complex.ofReal_sum] at he
  rw [he,mul_sum]
  calc
    _ = -tr ((∑ i, V i * A * V i) * A) := by
      rw [sum_mul,map_sum,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [trace_norm (hv.tangent i) (h.on_lie (hv.tangent i))]
      simp only [mul_assoc]
      ring
    _ = _ := by
      rw [hv.sandwich,h.dual,sub_mul,smul_mul_assoc,h.square,smul_mul_assoc,one_mul,
        map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring

theorem zero_block (hz : Module.finrank ℝ h.space = 0) (hx : X ∈ T.lie) :
    A * X * A = 0 := by
  have he : h.proj ⟨X,hx⟩ ∈ h.space := LinearMap.mem_range_self _ _
  rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at he
  exact congrArg Subtype.val he

theorem finrank : (Module.finrank ℂ (LinearMap.range A.toLinearMap) : ℂ) = tr A := by
  have hh : LinearMap.IsProj (LinearMap.range A.toLinearMap) A.toLinearMap := by
    refine ⟨fun _ => LinearMap.mem_range_self _ _,?_⟩
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun h.square x
  exact hh.trace.symm

end Projection
end Polar
end
end HeatKernel.ClassicalGroups
