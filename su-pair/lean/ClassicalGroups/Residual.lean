/-
Invariant orthogonal complement and real eigenlines for an antiunitary
symmetry. This handles an eigenvalue at the branch cut as well.
-/
import ClassicalGroups.Packet

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E}

namespace Packet

variable (A : Packet T U)

theorem space_anti {x : E} (h : x ∈ A.space) : T x ∈ A.space := by
  obtain ⟨h,hp,hn⟩ := (A.free_iff x).mp h
  apply (A.free_iff _).mpr
  refine ⟨A.list.free_anti h,?_,?_⟩
  · exact (congrArg (fun y => ⟪T x,y⟫_ℂ) A.p_real).symm.trans
      ((T.form x A.p).trans (by rw [hp,map_zero]))
  · exact (congrArg (fun y => ⟪T x,y⟫_ℂ) A.n_real).symm.trans
      ((T.form x A.n).trans (by rw [hn,map_zero]))

theorem space_invariant (h : Respects T U) {x : E} (hx : x ∈ A.space) :
    U x ∈ A.space := by
  rw [A.space_iff] at hx ⊢
  intro i
  have hh := U.inner_map_map x (A.cols i)
  rw [A.eigen h,inner_smul_right,hx] at hh
  have he : A.cols i ≠ 0 := fun he => by simpa [he] using A.orth.norm_eq_one i
  have hn := eig_unit he (A.eigen h i)
  exact (mul_eq_zero.mp hh).resolve_left (fun ho => by simp [ho] at hn)

theorem residual [FiniteDimensional ℂ E] (h : Respects T U) (hs : A.space ≠ ⊥) :
    ∃ (x : E) (z : ℂ), x ∈ A.space ∧ x ≠ 0 ∧ U x = z • x := by
  haveI : Nontrivial A.space := Submodule.nontrivial_iff_ne_bot.mpr hs
  let L : Module.End ℂ A.space := U.toLinearEquiv.toLinearMap.restrict
    (fun _ hx => A.space_invariant h hx)
  obtain ⟨z,hz⟩ := L.exists_eigenvalue
  obtain ⟨x,he,hx⟩ := hz.exists_hasEigenvector
  have he' := Module.End.mem_eigenspace_iff.mp he
  exact ⟨x.val,z,x.property,fun h => hx (Subtype.ext h),congrArg Subtype.val he'⟩

theorem real_axis (h : Respects T U) {x : E} {z : ℂ} (hx : x ∈ A.space) (hn : x ≠ 0)
    (he : U x = z • x) (ho : ⟪x,T x⟫_ℂ ≠ 0) :
    ∃ y ∈ A.space, ‖y‖ = 1 ∧ T y = y ∧ U y = z • y := by
  have hs := T.nonorth ho
  have hz : conj z = z := by rcases eig_real h he ho with e|e <;> simp [e]
  suffices ∃ y ∈ A.space, y ≠ 0 ∧ T y = y ∧ U y = z • y by
    obtain ⟨y,hy,ny,fy,ey⟩ := this
    exact ⟨unitize y,A.space.smul_mem _ hy,unitize_norm ny,unitize_fixed fy,unitize_eigen ey⟩
  by_cases ne : x + T x = 0
  · have et := eq_neg_of_add_eq_zero_right ne
    refine ⟨Complex.I • x,A.space.smul_mem _ hx,smul_ne_zero Complex.I_ne_zero hn,?_,?_⟩
    · rw [T.smul,Complex.conj_I,et,neg_smul,smul_neg,neg_neg]
    · rw [map_smul,he,smul_comm]
  refine ⟨x+T x,A.space.add_mem hx (A.space_anti hx),ne,?_,?_⟩
  · rw [T.add,T.square,hs,one_smul,add_comm]
  · rw [map_add,eig_mate h he,hz,he,smul_add]

end Packet
end Polar
end
end HeatKernel.ClassicalGroups
