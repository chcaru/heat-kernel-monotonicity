/-
Absolute summation over independent integer lifts in each column.
-/
import FirstFoot.LatTranslate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ}

theorem independent {f : Fin n → ℤ → ℝ} {a : Fin n → ℝ} (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun v : Fin n → ℤ => ∏ i, f i (v i)) (∏ i, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := h 0
    have h1 := ih (f := fun i => f i.succ) (a := fun i => a i.succ) fun i => h i.succ
    have hs := h0.summable.abs.mul_of_nonneg h1.summable.abs
      (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    rw [← (Fin.consEquiv (n := n) (fun _ => ℤ)).hasSum_iff,Fin.prod_univ_succ a]
    refine (h0.mul h1 ?_).congr_fun ?_
    · exact (show Summable (fun p : ℤ × (Fin n → ℤ) =>
        |f 0 p.1 * ∏ i, f i.succ (p.2 i)|) from by simp only [abs_mul]; exact hs).of_abs
    · intro p
      simp [Fin.prod_univ_succ,Fin.consEquiv]

end Lattice

end
end HeatKernel.FirstFoot
