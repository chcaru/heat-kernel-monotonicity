/-
The two half densities and their one-variable logarithmic derivatives in a regular chamber.
-/
import PolarHeat.TransportPotential
import PolarHeat.PolarDensity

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

def linearFactor (y : ℝ) := π*y
def sineFactor (y : ℝ) := sin (π*y)

def half (R : ι → Factor V) (g : ℝ → ℝ) (x : V) :=
  exp (∑ i, (R i).m / 2 * log (g ⟪(R i).a,x⟫))

structure Derives (g p : ℝ → ℝ) : Prop where
  ne : ∀ {y}, active y → g y ≠ 0
  smooth : ContDiff ℝ 2 g
  slope : ∀ {y}, active y → HasDerivAt (log ∘ g) (p y) y

lemma linear : Derives linearFactor rt := by
  refine ⟨fun h => mul_ne_zero pi_ne_zero h.ne,contDiff_const.mul contDiff_id,?_⟩
  intro y hy
  have h := ((hasDerivAt_id' y).const_mul π).log (mul_ne_zero pi_ne_zero hy.ne)
  apply h.congr_deriv
  unfold rt
  field_simp

lemma circular : Derives sineFactor ct := by
  refine ⟨fun h => h.sin,(contDiff_const.mul contDiff_id).sin,?_⟩
  intro y hy
  have h := ((hasDerivAt_id' y).const_mul π).sin.log hy.sin
  apply h.congr_deriv
  rw [ct,cot_eq_cos_div_sin]
  ring
end Jacobian
end
end PolarHeat.ClassicalType
