/-
Morse index as the maximal dimension of a strictly negative subspace.
-/
import ClassicalGroups.OrbitTangent

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

def NegativeDims (f : group T → ℝ) (P : group T) : Set ℕ :=
  {n | ∃ S : Submodule ℝ (↥T.lie), n = Module.finrank ℝ S ∧
    ∀ x : T.lie, x ∈ S → x.val ≠ 0 → along x.property (along x.property f) P < 0}

omit [FiniteDimensional ℂ E] in
theorem restrict_bound {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    {S : Submodule ℝ L} {p : L →ₗ[ℝ] L} (h : ∀ x ∈ S, p x = 0 → x = 0) :
    Module.finrank ℝ S ≤ Module.finrank ℝ (LinearMap.range p) := by
  apply LinearMap.finrank_le_finrank_of_injective (f := p.rangeRestrict.domRestrict S)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  exact Subtype.ext (h x.val x.property (congrArg Subtype.val hx))

variable {f : group T → ℝ}

theorem Normal.negative (hf : Normal f P) (hp : P * P = 1) (hx : X ∈ T.lie)
    (he : B P * X * B P = X) (hne : X ≠ 0) : along hx (along hx f) P < 0 := by
  obtain ⟨a,b,ha,_,h⟩ := hf
  have hz := (positive_space hp).mixed_zero X X
  rw [he,traceForm_symm] at hz
  rw [h,he,hz,mul_zero,zero_sub]
  exact neg_neg_of_pos (mul_pos ha (traceForm_pos hne))

theorem Normal.positive (hf : Normal f P) (hp : P * P = 1) (hx : X ∈ T.lie)
    (he : (1-B P) * X * (1-B P) = X) (hne : X ≠ 0) : 0 < along hx (along hx f) P := by
  obtain ⟨a,b,_,hb,h⟩ := hf
  have hz := (positive_space hp).mixed_zero X X
  rw [he] at hz
  rw [h,he,hz,mul_zero,sub_zero]
  exact mul_pos hb (traceForm_pos hne)

theorem Normal.index (hf : Normal f P) (hp : P * P = 1) :
    IsGreatest (NegativeDims f P) (Module.finrank ℝ (positive_space hp).space) := by
  have h := positive_space hp
  refine ⟨⟨h.space,rfl,fun x hx => hf.negative hp x.property ((h.space_iff _).mp hx)⟩,?_⟩
  rintro n ⟨S,rfl,hS⟩
  apply restrict_bound (p := h.proj)
  intro x hx he
  apply Subtype.ext
  change x.val = 0
  by_contra hn
  have hh := hS x hx hn
  obtain ⟨a,b,_,hb,heq⟩ := hf
  rw [heq,show B P * x.val * B P = 0 from congrArg Subtype.val he,h.other.energy] at hh
  have hz : traceForm (0:Op E) x.val = 0 := by simp [traceForm]
  rw [hz,mul_zero,sub_zero] at hh
  exact hh.not_ge (mul_nonneg hb.le (traceForm_nn _))
end Polar
end
end HeatKernel.ClassicalGroups
