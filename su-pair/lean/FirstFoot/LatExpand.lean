/-
Multilinearity against absolutely convergent series of column entries.
-/
import FirstFoot.LatComplete

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ}

theorem expand {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → Fin n → ℤ → ℝ}
    (h : ∀ i j, HasSum (a i j) (A i j)) :
    HasSum (fun v : Fin n → ℤ => (Matrix.of fun i j => a i j (v j)).det) A.det := by
  let g (p : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :=
    ((Equiv.Perm.sign p:ℤ):ℝ) * ∏ i, a (p i) i (v i)
  let f (p : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign p:ℤ):ℝ) * ∏ i, A (p i) i
  have hp (p : Equiv.Perm (Fin n)) : HasSum (g p) (f p) :=
    (independent (f := fun i => a (p i) i) (a := fun i => A (p i) i)
      fun i => h (p i) i).mul_left _
  rw [Matrix.det_apply']
  refine (hasSum_sum (s := univ) (f := g) (a := f) fun p _ => hp p).congr_fun ?_
  intro v
  rw [Matrix.det_apply']
  rfl

end Lattice

end
end HeatKernel.FirstFoot
