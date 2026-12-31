/-
Identify the actual Euclidean Laplacians in the polar quotient formula.
-/
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import PolarHeat.JacobianLaplacian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

namespace Jacobian

variable {p g : ℝ → ℝ} {C : ℝ}

open InnerProductSpace
open scoped Laplacian
variable [FiniteDimensional ℝ V] {n : ι → ℕ}

lemma trace_formula (v : V → ℝ) (x : V) : Δ v x = lap v x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (stdOrthonormalBasis ℝ V)]
  apply sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  rfl

def algebraic (R : ι → Factor V) (x : V) :=
  ∏ i, |π * ⟪(R i).a,x⟫| ^ ((R i).m / 2)

def geometric (R : ι → Factor V) (n : ι → ℕ) (x : V) :=
  √(Harmonic.jac R n x)

theorem division (hn : Harmonic.Natural R n) (h : Generic R x) :
    (amp R x = algebraic R x / geometric R n x) ∧
    (Δ (algebraic R) x / algebraic R x = pot R rt 0 x) ∧
    (Δ (geometric R n) x / geometric R n x = pot R ct (π^2) x) ∧
    radialOp R (amp R) x / amp R x = Δ (algebraic R) x / algebraic R x -
      Δ (geometric R n) x / geometric R n x := by
  have d : half R linearFactor =ᶠ[𝓝 x] algebraic R := h.near.mono fun _ hy => linear.product hy
  have e : half R sineFactor =ᶠ[𝓝 x] geometric R n := h.near.mono fun _ hy => density hn hy
  have l (u v : V → ℝ) (hu : u =ᶠ[𝓝 x] v) : Δ u x = Δ v x := by
    rw [trace_formula,trace_formula]
    unfold lap
    simp only [second,hu.fderiv.fderiv_eq]
  rw [← d.eq_of_nhds,← e.eq_of_nhds,← l _ _ d,← l _ _ e,trace_formula,trace_formula,
    linear.quotient rational_law h,circular.quotient trigonometric_law h]
  exact ⟨amplitude h,rfl,rfl,h.ratio⟩
end Jacobian
end
end PolarHeat.ClassicalType
