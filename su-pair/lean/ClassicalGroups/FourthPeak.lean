/-
The degree-four assertion at iI, via a spectral identity with SO(6). No spin covering is assumed.
-/
import ClassicalGroups.FourWeights
import ClassicalGroups.Bott
import ClassicalGroups.ScalarType

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl
open HeatKernel.ClassicalGroups Six

variable {t : ℝ}

open HeatKernel.ClassicalGroups.Polar

def six := SO (show 2 ≤ 6 by decide)

theorem match_four :
    ∃ P : six.El, rep P = -1 ∧ ∀ t : ℝ, 0 < t →
      density t (scalar (0:Fin 4) 1) = six.heat t 1 P := by
  obtain ⟨P,hu,h⟩ := six.bottom (by rfl)
  refine ⟨P,hu,fun t ht => ?_⟩
  have hx := six.minimum_iff ht |>.mp ((h t ht P).mpr rfl)
  rw [fourth ht]
  change _ = six.G.radial t (six.x P)
  rw [hx]
  rfl

theorem time_four (ht : 0 < t) :
    0 < deriv (fun r => density r (scalar (0:Fin 4) 1)) t := by
  obtain ⟨P,hP,he⟩ := match_four
  have h : (fun r => density r (scalar (0:Fin 4) 1)) =ᶠ[𝓝 t] fun r => six.heat r 1 P :=
    (lt_mem_nhds ht).mono (fun _ h => he _ h)
  rw [h.deriv_eq]
  exact six.bottom_deriv hP ht

theorem degree_four : ∃ P : SU 4, P.val = Complex.I • (1:Mat 4) ∧
    ∀ t : ℝ, 0 < t →
      0 < deriv (fun r => MatrixHeat.heat r 1 P) t ∧
      (∀ᶠ Q in 𝓝[≠] P, MatrixHeat.heat t 1 P < MatrixHeat.heat t 1 Q) ∧
      ∀ X : Mat 4, Geometric.Tangent X → X ≠ 0 →
        0 < iteratedDeriv 2 (fun s : ℝ => space (by decide) t P (s • X)) 0 := by
  refine ⟨scalar 0 1,by rw [scalar_eq,fourth_root],fun t ht => ?_⟩
  simp only [MatrixHeat.heat,inv_one,one_mul]
  refine ⟨time_four ht,strict_min (by decide) _ _ ht (time_four ht),fun X hx hn => ?_⟩
  rw [second_line (space_smooth _ ht _),scalar_hessian (by decide) _ _ ht hx,
    MetricHeat.pairing_self hx]
  exact mul_pos (div_pos (time_four ht) (by norm_num))
    ((speedSq_nonneg X).lt_of_ne fun h => hn (MetricHeat.speed_zero h.symm))
end
end HeatKernel.FirstFoot.Transitions
