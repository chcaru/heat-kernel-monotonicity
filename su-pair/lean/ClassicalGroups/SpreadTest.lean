/-
Exact spread test for SU(n), using turns rather than radians.
-/
import ClassicalGroups.AntipodalFiber

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem spread {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hz : ∑ i, u i = 0) :
    Minimizing (generator u) ↔ ∀ i j, u i-u j ≤ 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  constructor
  · intro hm
    obtain ⟨B,h⟩ := MetricHeat.coordinates_exist hn
    have ht : Geometric.Tangent (generator u) := ⟨Turns.skew u,Turns.traceless.mpr hz⟩
    let b := MatrixHeat.diag u hz
    have he : NormedSpace.exp (generator u) = ((1:SU n)⁻¹*b).val := by
      rw [Turns.exponential,inv_one,one_mul];rfl
    have hc := (CommonRay.arc_midpoint h 1 b ht hm (Turns.cost_nonneg u) he).1
    have hv : view (1 : unitary (Mat n)) ((1:SU n)⁻¹*b) = Turns.point u := by
      rw [inv_one,one_mul,view_eq]
      change Turns.point u * 1 = 1 * Turns.point u
      rw [one_mul,mul_one]
    exact SmallRanks.span (forced_width (h := h) hn 1 hv hz hc)
  intro hh
  obtain ⟨k,_,hk⟩ := exists_min_image univ u univ_nonempty
  refine minimizing hz ⟨u k + 1/2,fun i => ?_⟩
  constructor <;> linarith [hk i (mem_univ i),hh i k]
end
end HeatKernel.FirstFoot.Cover
