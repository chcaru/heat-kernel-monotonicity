/-
Both Euclidean Laplacian ratios in rank three, with their constants and all six long-root terms.
-/
import PolarHeat.JacobianTraceFormula
import PolarHeat.TripleTrace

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

theorem triple (a : Data (n:=2) r 2 0 1 f R L) (hs : Simple R)
    (hn : Harmonic.Natural R n) (hx : Inside r f x) :
    let v := entry r f x
    (Δ (algebraic R) x / algebraic R x =
      -longs (fun y => (1/y)^2) (v 0) (v 1) (v 2) / 2 / r) ∧
    (Δ (geometric R n) x / geometric R n x =
      (-17*π^2 - longs (fun y => (π*cot (π*y))^2) (v 0) (v 1) (v 2) / 2) / r) ∧
    (radialOp R (amp R) x / amp R x =
      (14*π^2 - longs (fun y => Triple.g y + y*gp y) (v 0) (v 1) (v 2) / 2)/r) := by
  intro v
  obtain ⟨_,d,e,_⟩ := division hn (a.generic hs hx)
  rw [d,e,a.pot_formula rational_law,a.pot_formula trigonometric_law,
    rational_law.ident hx,trigonometric_law.ident hx,mul_zero,zero_sub]
  exact ⟨by simp only [neg_div,rt,v],rfl,a.transport_ratio hs hx⟩
end Jacobian
end
end PolarHeat.ClassicalType
