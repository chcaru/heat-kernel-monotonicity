/-
The skew and antilinear constraints kill the residual real and imaginary scalars.
-/
import PolarHeat.ConnectedWeights

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

open Matrix RotationGroup
open scoped Matrix.Norms.Frobenius Classical
attribute [local instance] RotationGroup.euclidean

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma scalar_skew [Nonempty ι] {s : ℝ} {B : Mat ι}
    (h : (fromBlocks (s • (1 : Mat ι)) (-B) B (s • 1))ᵀ =
      -fromBlocks (s • (1 : Mat ι)) (-B) B (s • 1)) : s = 0 := by
  rw [fromBlocks_transpose,fromBlocks_neg,fromBlocks_inj] at h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e := congrArg (fun A => A i i) h.1
  simp at e
  linarith

lemma scalar_twist {A C : Mat ι} (hc : C ≠ 0) {s : ℝ}
    (h : Commute (anti C) (fromBlocks A (-(s • 1)) (s • 1) A)) : s = 0 := by
  have t := h.eq
  rw [anti,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_inj] at t
  have he := t.2.2.1
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_neg] at he
  have hs : s • C = 0 := by
    ext i j
    have e := congrArg (fun B => B i j) he
    change -(s • C) i j = (s • C) i j at e
    rw [Matrix.zero_apply]
    linarith
  exact (smul_eq_zero.mp hs).resolve_right hc

end
end PolarHeat.Seven
