/-
Exact recovery of a Banach-valued Taylor coefficient from equally spaced samples.
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n j : ℕ} {h C B : ℝ}

def row (j i : Fin n) : ℝ := (Matrix.vandermonde (fun p : Fin n => (p.val:ℝ)))⁻¹ j i

theorem dual (j k : Fin n) : ∑ i : Fin n,row j i * (i.val:ℝ)^k.val = if j = k then 1 else 0 := by
  let A := Matrix.vandermonde (fun p : Fin n => (p.val:ℝ))
  have hp : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
    (fun _ _ h => Fin.ext (Nat.cast_injective h)))
  change (A⁻¹ * A) j k = _
  rw [Matrix.nonsing_inv_mul _ hp,Matrix.one_apply]

theorem recover (f : ℝ → E) (s : Set ℝ) (j : Fin (n+1)) (h : ℝ) :
    ∑ i : Fin (n+1),row j i • taylorWithinEval f n s 0 (i.val*h) =
    ((j.val.factorial:ℝ)⁻¹ * h^j.val) • iteratedDerivWithin j.val f s 0 := by
  have he (i : Fin (n+1)) : taylorWithinEval f n s 0 (i.val*h) =
      ∑ k : Fin (n+1), (i.val:ℝ)^k.val •
        (((k.val.factorial:ℝ)⁻¹ * h^k.val) • iteratedDerivWithin k.val f s 0) := by
    rw [taylor_within_apply,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [sub_zero,mul_pow,smul_smul]
    congr 1
    ring
  simp_rw [he,smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← sum_smul,← mul_assoc,← sum_mul,dual]
  simp [ite_mul,ite_smul]
end Stencil
end
end PolarHeat.Geometry
