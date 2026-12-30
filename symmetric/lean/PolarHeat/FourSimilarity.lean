/-
The explicit similarity from the metric dual lattice to the original D₄ lattice.
-/
import PolarHeat.ExactDualGrid
import PolarHeat.DoubleRotationImage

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

open scoped ContDiff

variable {b : Fin 4 → V}
namespace Chart

theorem dual_similarity (h : ClassicalType.Chart r b) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ i, T (b i) = r • blocks b i) ∧
      (∀ x, ‖T x‖ ^ 2 = 2 * r^2 * ‖x‖ ^ 2) ∧ (∀ x, integerOn (even b) x ↔ T x ∈ even b) := by
  obtain ⟨A,he,ha,hl⟩ := h.double_rotation
  have hv (x : V) : x ∈ half b ↔ A x ∈ even b := by
    rw [← hl,Submodule.mem_map]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,by rintro ⟨y,hy,hey⟩; rwa [← A.injective hey]⟩
  refine ⟨(LinearEquiv.smulOfNeZero ℝ V r h.positive.ne').trans A,fun i => ?_,fun x => ?_,
    fun x => (h.exact_dual x).trans (hv _)⟩
  · simp [he]
  change ‖A (r • x)‖^2 = _
  rw [ha,norm_smul,Real.norm_eq_abs,abs_of_pos h.positive]
  ring

end Chart
end
end PolarHeat.ClassicalType
