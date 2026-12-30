/-
The small-time tangential derivative in type A and its nonzero rational part.
-/
import PolarHeat.CyclicRationalPart
import PolarHeat.CyclicStratum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Riemann Stratum
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

theorem Family.first_slope (a : Family r m e R) (h : StarFlow R G) (hij : i ≠ j) :
    let u := 1/((n:ℝ)-1)
    let q := point e i j
    let d := direction e j
    let z := m * n * (((n:ℝ)-2)*fSlope u - fSlope (1-u)) / 2
    (0 < ∑ k ∈ varying R q, (R k).m / 2 * ⟪(R k).a,d⟫ / ⟪(R k).a,q⟫) ∧ z < 0 ∧
      Tendsto (fun t => fderiv ℝ (G t) q d / G t q) (𝓝[>] 0) (𝓝 z) := by
  have hd := a.model h.central
  dsimp only
  rw [← hd.foot_value hij]
  exact ⟨hd.foot_rational hij,hd.foot_sign hij,
    first_log h (a.line h.central hij) (a.toFrame.perpendicular hij)⟩

end
end PolarHeat.TypeA
