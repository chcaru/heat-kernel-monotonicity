/-
The constrained orthogonal centralizer consists solely of scalar signs.
-/
import PolarHeat.SevenNormalizer
import PolarHeat.SubrotationCenter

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

lemma scalar_matrix (g : Diagram 1 a) {Z : M a}
    (hi : Commute (complexI (Node a)) Z) (hj : Commute (anti (twist a)) Z)
    (h : ∀ A ∈ alg a, Commute Z A) : ∃ c : ℝ, Z = c • (1 : M a) := by
  obtain ⟨A,B,rfl⟩ := comm_I hi
  have t (v) := comm_im (h _ (H_mem a v))
  have u (x) (hx : x ∈ roots a) := comm_re (h _ (P_mem hx))
  obtain ⟨r,rfl⟩ := scalar g (A := A) (fun v => (t v).1) (fun x hx => (u x hx).1)
  obtain ⟨s,rfl⟩ := scalar g (A := B) (fun v => (t v).2) (fun x hx => (u x hx).2)
  have hs := scalar_twist (twist_ne g) hj
  subst s
  refine ⟨r,?_⟩
  rw [← fromBlocks_one (l := Node a) (m := Node a),fromBlocks_smul]
  simp

lemma scalar_sign {z : SO (Index a)} (c : ℝ) (h : z.val = c • (1 : M a)) :
    z.val = 1 ∨ z.val = -1 := by
  have ht := right_inverse z
  rw [h,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    smul_smul,← sq] at ht
  let i : Index a := .inl ⟨_,base_mem a⟩
  have he : c^2 = 1 := by simpa using congrArg (fun B => B i i) ht
  rcases sq_eq_one_iff.mp he with rfl|rfl <;> simp [h]

end
end PolarHeat.Seven
