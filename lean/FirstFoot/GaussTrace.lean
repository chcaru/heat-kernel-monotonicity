/-
Differentiating the middle determinant gives exactly the omitted-column minor.
-/
import FirstFoot.GaussBank

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {m : ℕ} {t : ℝ}

def traceRow (n σ : ℕ) (y t x : ℝ) (r : ℕ) : Vec n :=
  fun i => column σ y t x r (consecutive n i)

def traceTable (n : ℕ) (f : Heat m) (t x : ℝ) : Fin m → Vec n :=
  fun j i => f.p t x (consecutive n i) j

theorem trace_eval (f : Heat m) (t x : ℝ) :
    f.eval t x = det (traceTable m f t x) :=
  (Matrix.det_transpose (Matrix.of (f.p t x ∘ consecutive m))).symm

theorem trace_prepend (n : ℕ) (f : Heat m) (σ : ℕ) (y t x : ℝ) (r : ℕ) :
    traceTable n (prepend f σ y r) t x =
      head (traceRow n σ y t x r) (traceTable n f t x) := by
  funext j i
  cases j using Fin.cases <;> simp [traceTable,traceRow,prepend]

theorem prepend_eval (f : Heat m) (σ : ℕ) (y t x : ℝ) (r : ℕ) :
    (prepend f σ y r).eval t x =
      functional (traceTable (m+1) f t x) (traceRow (m+1) σ y t x r) := by
  rw [trace_eval,trace_prepend]
  rfl

theorem prepend_deriv (f : Heat m) (σ : ℕ) (y x : ℝ) (ht : 0 < t) (r : ℕ) :
    HasDerivAt (fun z => (prepend f σ z r).eval t x)
      ((prepend f σ y (r+1)).eval t x) y := by
  simp only [prepend_eval]
  have h : HasDerivAt (fun z => traceRow (m+1) σ z t x r)
      (traceRow (m+1) σ y t x (r+1)) y :=
    hasDerivAt_pi.mpr fun i => column_turn σ _ ht y x r
  let L := LinearMap.toContinuousLinearMap (functional (traceTable (m+1) f t x))
  exact L.hasFDerivAt.comp_hasDerivAt y h

theorem tangent (m σ : ℕ) (y x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun h => (bank m σ (y+h) 1).eval t x)
      ((bank m σ y 2).tangent.eval t x) 0 := by
  have hd := (prepend_deriv (common m σ) σ (y+0) x ht 0).comp 0
    ((hasDerivAt_id' (0:ℝ)).const_add y)
  rw [add_zero,mul_one] at hd
  rw [bank,bank,skip]
  exact hd

end Gaussian

end
end HeatKernel.FirstFoot
