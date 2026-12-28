/-
Orthonormal coordinates for the real Lie algebra with its given trace
metric. Completeness of the axes is an exact reconstruction identity.
-/
import ClassicalGroups.Transpose

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

def traceForm (A B : Op E) : ℝ := (tr (star A * B)).re / 2

theorem traceForm_symm (A B : Op E) : traceForm B A = traceForm A B := by
  unfold traceForm
  rw [← Complex.conj_re (tr (star B * A)),← tr_star,star_mul,star_star]

theorem traceForm_skew {T : Anti E} {X : Op E} (h : X ∈ T.lie) (A : Op E) :
    traceForm X A = -(tr (X * A)).re / 2 := by
  simp [traceForm,Anti.skew h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Axes (T : Anti E) (X : ι → Op E) : Prop where
  tangent : ∀ i, X i ∈ T.lie
  orthogonal : ∀ i j, traceForm (X i) (X j) = if i = j then (1:ℝ) else 0
  complete : ∀ A ∈ T.lie, ∑ i, traceForm (X i) A • X i = A

namespace Anti

variable (T : Anti E)

abbrev core : InnerProductSpace.Core ℝ (↥T.lie) where
  inner A B := traceForm A.val B.val
  conj_inner_symm A B := traceForm_symm A.val B.val
  re_inner_nonneg A := div_nonneg (tr_energy_nn A.val) (by norm_num)
  add_left A B C := by
    change traceForm (A.val + B.val) C.val = traceForm A.val C.val + traceForm B.val C.val
    simp [traceForm,add_mul,add_div]
  smul_left A B c := by
    change traceForm (c • A.val) B.val = c * traceForm A.val B.val
    simp [traceForm,mul_div_assoc]
  definite A h := Subtype.ext (tr_energy_eq_zero A.val (by
    change (tr (star A.val * A.val)).re / 2 = 0 at h
    linarith))

theorem coordinates {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    (c : InnerProductSpace.Core ℝ D) :
    ∃ (d : ℕ) (X : Fin d → D), (∀ i j, c.inner (X i) (X j) =
      if i = j then (1:ℝ) else 0) ∧ ∀ A, ∑ i, c.inner (X i) A • X i = A := by
  letI := c
  letI : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ D := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ D
  refine ⟨_,b,orthonormal_iff_ite.mp b.orthonormal,fun A => ?_⟩
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr A

theorem axes : ∃ (d : ℕ) (X : Fin d → Op E), Axes T X := by
  obtain ⟨d,b,ho,hb⟩ := coordinates T.core
  refine ⟨d,fun i => (b i).val,fun i => (b i).property,ho,?_⟩
  intro A ha
  have hh := congrArg T.lie.subtype (hb ⟨A,ha⟩)
  simp only [map_sum,map_smul] at hh
  exact hh

end Anti
end Polar
end
end HeatKernel.ClassicalGroups
