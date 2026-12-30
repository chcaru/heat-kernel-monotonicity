/-
A noncentral logarithm detects a singular root orthogonal to all fixed directions.
-/
import PolarHeat.SliceKernels

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

open Metric
variable [FiniteDimensional ℝ T] (h : M.Flat F)

open Real
variable [Fintype (M.Root F)]

include s in
theorem singular_root (x : F) (he : M.point x = y) (hw : w ∈ s.space)
    (hn : ¬ Commute (M.P x) (M.P w)) :
    ∃ i : M.Root F, ((M.roots h i).a:T) ∈ s.crossSection ∧
      ∃ n : ℤ, ⟪(M.roots h i).a,x⟫ = n := by
  let z := M.jac x x w
  have hz : z ≠ 0 := fun h => hn (M.jac_kernel.mp h)
  have hk : M.jacobi h x z = 0 := s.killed h x he hw
  have hj : ∃ i : M.Root F, (M.joint i.1).starProjection z ≠ 0 := by
    by_contra! hc
    have hf := M.flat_component h x z
    rw [hk,map_zero] at hf
    apply hz
    rw [M.projections h z,← hf,Finset.sum_eq_zero fun i _ => hc i,zero_add]
  obtain ⟨i,hi⟩ := hj
  refine ⟨i,⟨(M.roots h i).a.2,?_⟩,?_⟩
  · let u := (M.joint i.1).starProjection z
    have hu : u ∈ M.joint i.1 := (M.joint i.1).starProjection_apply_mem z
    have hip : ⟪z,u⟫ ≠ 0 := by
      unfold u
      rw [inner_project]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hi)
    have hnw : ⟪w,u⟫ ≠ 0 := by
      intro e
      apply hip
      change ⟪M.jac x x w,u⟫ = 0
      rw [M.jac_adjoint,M.root_eq h i hu,real_inner_smul_right,e,mul_zero]
    refine (Submodule.mem_orthogonal _ _).mpr (fun b hb => ?_)
    let a : F := ⟨b,s.fixed_le h hb⟩
    have hj := M.jac_adjoint a a w u
    rw [s.fixed_kernel hb hw,inner_zero_left,M.root_eq h i hu,real_inner_smul_right,
      ← M.pairing] at hj
    change ⟪a,(M.roots h i).a⟫ = 0
    rw [real_inner_comm]
    by_contra hc
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hc)
      (mul_ne_zero pi_ne_zero hc)) hnw) hj.symm
  have hs := M.root_component h i x z
  rw [hk,map_zero] at hs
  have ht := (smul_eq_zero.mp hs.symm).resolve_right hi
  have hn' : ⟪M.weight h i,x⟫ ≠ 0 := by intro h';rw [h',sinc_zero] at ht;exact one_ne_zero ht
  rw [sinc_of_ne_zero hn'] at ht
  obtain ⟨n,en⟩ := sin_eq_zero_iff.mp ((div_eq_zero_iff.mp ht).resolve_right hn')
  refine ⟨n,mul_left_cancel₀ pi_ne_zero ?_⟩
  rw [M.pairing,← en,mul_comm]
end Slice
end SymmetricPair
end
end PolarHeat
