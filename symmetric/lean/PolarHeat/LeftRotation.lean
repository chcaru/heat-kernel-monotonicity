/-
Integrate the left matrix equation on an invariant plane and on the fixed directions.
-/
import PolarHeat.AdjointRotation

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

lemma left_eq (f : ℝ → R) (hf : ∀ t, HasDerivAt f (A * f t) t) :
    exp A * f 0 = f 1 := by
  let g := fun s => flow A (-s) * f s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hl : HasDerivAt (fun u => flow A (-u)) (-(flow A (-s)*A)) s := by
      simpa [Function.comp_def] using (tangent A (-s)).scomp s (hasDerivAt_id' s).neg
    have ht := hl.mul (hf s)
    rw [neg_mul,mul_assoc,neg_add_cancel] at ht
    exact ht
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 1
  have ht : f 0 = flow A (-1) * f 1 := by simpa [g] using he
  rw [ht,← mul_assoc,show exp A = flow A 1 by simp [flow],reverse,one_mul]

lemma left_fix (hb : A * B = 0) : exp A * B = B :=
  left_eq (A := A) (fun _ => B) fun t => by rw [hb]; exact hasDerivAt_const t B

lemma left_plane (hb : A * B = r • C) (hc : A * C = -(r • B)) :
    exp A * B = Real.cos r • B + Real.sin r • C := by
  let f := fun s : ℝ => Real.cos (s*r) • B + Real.sin (s*r) • C
  have hf (s) : HasDerivAt f (A * f s) s := by
    have hd : HasDerivAt (fun x : ℝ => x*r) r s := by
      simpa using (hasDerivAt_id' s).mul_const r
    have he := (hd.cos.smul_const B).add (hd.sin.smul_const C)
    rw [show f s = _ from rfl,mul_add,mul_smul_comm,mul_smul_comm,hb,hc,smul_neg,
      smul_smul,smul_smul,← neg_smul,← neg_mul,add_comm]
    exact he
  simpa [f] using left_eq f hf

end
end PolarHeat.MatrixFlow
