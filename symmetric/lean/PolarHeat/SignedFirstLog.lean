/-
The B and D tangential logarithmic derivative and the only possible cancellation.
-/
import PolarHeat.SignedFaceTest
import PolarHeat.NormalSlopeLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open Riemann Stratum
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}

theorem Family.first_slope (a : Family r s 0 m f R) (h : StarFlow R G)
    (hn : 2 ≤ n) (hd : n = 3 → 0 < s) :
    let q := point f 1 2
    let d := direction f 1 2
    let z := (2*m*((n:ℝ)-3)+s)/2 * (2*fSlope (1/3) - fSlope (2/3))
    Tendsto (fun t => fderiv ℝ (G t) q d / G t q) (𝓝[>] 0) (𝓝 z) ∧
      (z = 0 ↔ n = 2 ∧ s = 2*m) := by
  obtain ⟨hi,hj,he⟩ := two hn
  let b := a.model h.central
  dsimp only
  rw [← show ampSlope R (point f 1 2) (direction f 1 2) =
    (2*m*((n:ℝ)-3)+s)/2 * (2*fSlope (1/3) - fSlope (2/3)) from b.slope hi hj he]
  refine ⟨first_log h (a.line h.central hi hj he) (a.toChart.perpendicular hi hj he),
    b.cancellation hn hd hi hj he,?_⟩
  rintro ⟨rfl,rfl⟩
  rw [b.slope hi hj he]
  norm_num

end
end PolarHeat.ClassicalType
