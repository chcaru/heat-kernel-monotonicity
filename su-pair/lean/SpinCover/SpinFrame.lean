/-
Orthonormal frames for the lifted metric and invariance of the trace of a bilinear form.
-/
import SpinCover.SpinStable

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def dot (X Y : Tangent n) := traceForm X.val Y.val

theorem dot_symm (X Y : Tangent n) : dot Y X = dot X Y := traceForm_symm _ _

structure Frame (n : ℕ) where
  d : ℕ
  V : Fin d → Tangent n
  identity : Axes (realForm n) (fun i => (V i).val)

theorem frame_exists (n : ℕ) : Nonempty (Frame n) := by
  obtain ⟨d,V,h⟩ := (realForm n).axes
  exact ⟨d,fun i => ⟨V i,h.tangent i⟩,h⟩

namespace Frame
variable (a : Frame n)

theorem complete (X : Tangent n) : ∑ i, dot (a.V i) X • a.V i = X := by
  have h := a.identity.complete X.val X.property
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact h

theorem transformed (φ : Change n) (X : Tangent n) :
    ∑ i, dot (φ.orth.adj (a.V i)) X • φ.orth.adj (a.V i) = X := by
  obtain ⟨Y,rfl⟩ := φ.orth.onto X
  have h := congrArg φ.orth.adj (a.complete Y)
  simp only [dot,φ.orth.form,map_sum,map_smul] at h ⊢
  exact h

theorem trace {W : Type} [AddCommGroup W] [Module ℝ W]
    (B : Tangent n →ₗ[ℝ] Tangent n →ₗ[ℝ] W) (φ : Change n) :
    ∑ i, B (φ.orth.adj (a.V i)) (φ.orth.adj (a.V i)) = ∑ i, B (a.V i) (a.V i) := by
  calc
    _ = ∑ i, ∑ j, dot (φ.orth.adj (a.V i)) (a.V j) •
        B (a.V j) (φ.orth.adj (a.V i)) := by
      apply sum_congr rfl
      intro i _
      conv_lhs => arg 1; rw [← a.complete (φ.orth.adj (a.V i))]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,dot_symm (φ.orth.adj _)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      conv_rhs => arg 2; rw [← a.transformed φ (a.V j)]
      rw [map_sum]
      simp only [map_smul]

end Frame
end
end HeatKernel.Spin
