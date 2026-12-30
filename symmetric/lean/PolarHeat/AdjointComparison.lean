/-
Lift a solution of the adjoint differential equation from a finite-dimensional linear system.
-/
import PolarHeat.AdjointRotation
import PolarHeat.SkewMatrixFlow

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

theorem integrate [FiniteDimensional ℝ T] (a : T →L[ℝ] T) (p : T →L[ℝ] Op H)
    (A : Op H) (h : ∀ v, p (a v) = ⁅A,p v⁆) (x : T) (t : ℝ) :
    flow A t * p x * flow A (-t) = p (flow a t x) := by
  have hd (s : ℝ) :
      HasDerivAt (fun u => p (flow a u x)) ⁅A,p (flow a s x)⁆ s := by
    have hc : Commute (flow a s) a := ((Commute.refl a).smul_left s).exp_left
    have h₁ := (tangent a s).clm_apply (hasDerivAt_const s x)
    rw [hc.eq,map_zero,add_zero] at h₁
    rw [← h]
    exact p.hasFDerivAt.comp_hasDerivAt s h₁
  simpa only [start,one_apply_eq_self] using adjoint_eq hd t

end CartanMatrix
end
end PolarHeat
