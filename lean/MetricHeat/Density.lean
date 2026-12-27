/-
The density-weighted inverse of a metric along an axis. The argument
only uses entrywise differentiability at zero, evenness and the value
at the center. The inverse is expanded by cofactors.
-/
import MetricHeat.Coefficients
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem det_diff
    (h : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) 0) :
    DifferentiableAt ℝ (fun s => (A s).det) 0 := by
  simp only [det_apply']
  refine DifferentiableAt.fun_sum (fun σ _ => (differentiableAt_const _).mul ?_)
  have hd := DifferentiableAt.finsetProd (u := univ) (f := fun i s => A s (σ i) i)
    (fun i _ => h (σ i) i)
  simpa only [Finset.prod_fn] using hd

theorem inv_diff
    (h : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) 0)
    (h0 : A 0 = 1) (i j : Fin d) :
    DifferentiableAt ℝ (fun s => (A s)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  refine ((det_diff h).inv (by rw [h0,det_one]; exact one_ne_zero)).mul ?_
  apply det_diff
  intro k l
  by_cases he : k = j
  · simp only [updateRow_apply,he]
    exact differentiableAt_const _
  simp only [updateRow_apply,if_neg he]
  exact h k l

theorem deriv_even {f : ℝ → ℝ} (h : DifferentiableAt ℝ f 0)
    (he : ∀ x, f (-x) = f x) : HasDerivAt f 0 0 := by
  have h' := h.hasDerivAt.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have e : f ∘ (-(fun x : ℝ => x)) = f := funext he
  rw [e] at h'
  have hh := h.hasDerivAt.unique h'
  have hz : deriv f 0 = 0 := by linarith
  have hd := h.hasDerivAt
  rwa [hz] at hd

def densityInv (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :=
  Real.sqrt M.det * M⁻¹ i j

theorem densityInv_one (i j : Fin d) :
    densityInv (1 : Matrix (Fin d) (Fin d) ℝ) i j = if i = j then 1 else 0 := by
  simp [densityInv,one_apply]

theorem densityInv_deriv
    (h : ∀ i j, DifferentiableAt ℝ (fun s => A s i j) 0)
    (h0 : A 0 = 1) (he : ∀ s, A (-s) = A s) (i j : Fin d) :
    HasDerivAt (fun s => densityInv (A s) i j) 0 0 := by
  refine deriv_even ?_ (fun s => by rw [he])
  exact ((det_diff h).sqrt (by rw [h0,det_one]; exact one_ne_zero)).mul (inv_diff h h0 i j)

end
end HeatKernel.FirstFoot.MetricHeat
