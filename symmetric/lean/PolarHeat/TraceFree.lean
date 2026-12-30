/-
Orthogonal conjugation on the real symmetric traceless subspace.
-/
import PolarHeat.RotationGenerators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def zeroTrace : Submodule ℝ G where
  carrier := {A | A.IsSymm ∧ A.trace = 0}
  zero_mem' := ⟨transpose_zero,trace_zero _ _⟩
  add_mem' {A B} h g := ⟨show (A+B)ᵀ = _ by rw [transpose_add,h.1.eq,g.1.eq],
    by rw [trace_add,h.2,g.2,add_zero]⟩
  smul_mem' c A h := ⟨show (c • A)ᵀ = _ by rw [transpose_smul,h.1.eq],
    by rw [trace_smul,h.2,smul_zero]⟩

theorem traceless : A ∈ zeroTrace ↔ A.IsSymm ∧ A.trace = 0 := Iff.rfl

def turn (D A : G) := D * A * Dᵀ

theorem turn_mem (hd : D ∈ orthogonalGroup Nine ℝ) (ha : A ∈ zeroTrace) :
    turn D A ∈ zeroTrace := by
  obtain ⟨h₁,h₂⟩ := traceless.mp ha
  unfold turn
  refine ⟨?_,?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose,h₁.eq,Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hd,Matrix.one_mul,h₂]

def Closed (M : Submodule ℝ G) : Prop :=
  M ≤ zeroTrace ∧ ∀ D ∈ specialOrthogonalGroup Nine ℝ, ∀ A ∈ M, turn D A ∈ M

theorem Closed.orthogonal (h : Closed M) (hd : D ∈ orthogonalGroup Nine ℝ) (ha : A ∈ M) :
    turn D A ∈ M := by
  rcases orient hd with e|e
  · exact h.2 D e _ ha
  have := h.2 _ e _ ha
  simpa [turn] using this

end
end PolarHeat.Grassmann
