/-
Metric universal cover with opposite geodesic monotonicity for every positive time.
-/
import ClassicalGroups.SixCover
import SmallRanks.Dichotomy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

variable {d : ℕ} {V : Fin d → Mat 4}

theorem local_distance (h : MetricHeat.Axes V) (A B : SU 4)
    (hsmall : h.space.dist A B < π/2) :
    six.dist (project A) (project B) = h.space.dist A B := by
  obtain ⟨u,⟨hz,U,hu⟩,_,hc,_⟩ := CommonRay.intrinsic (by decide) h A B
  have hn : 0 ≤ h.space.dist A B := @dist_nonneg _ h.space.toPseudoMetricSpace A B
  have hs : cost (generator u) < π^2/2 := by nlinarith [pi_pos]
  have he : Resolves (rotated U) (project A).val (project B).val (paired u) := by
    refine ⟨paired_small u hz hs,fun i => ?_⟩
    have hh := congrArg (action A) (spectral U hu i)
    rw [← action_mul,mul_inv_cancel_left,map_smul] at hh
    exact hh
  have hm := six.price_eq (project A) (project B) he
  rw [he.price_eq,square_paired hz,← hc] at hm
  nlinarith [six.dist_nn (project A) (project B)]

theorem cover_result :
    Decreases six ∧ SimplyConnectedSpace (SU 4) ∧ Function.Surjective project ∧
    IsCoveringMap project ∧
    ∃ (V : Fin (4^2-1) → Mat 4) (h : MetricHeat.Axes V),
      (∀ A B : SU 4, h.space.dist A B < π/2 →
        six.dist (project A) (project B) = h.space.dist A B) ∧
      (∀ a, MetricHeat.Kernel (by decide : 0 < 4) h a (fun t => MatrixHeat.heat t a)) ∧
      ∀ t : ℝ, 0 < t → MetricHeat.Rising h (MatrixHeat.heat t) ∧
        ∀ a K, MetricHeat.Kernel (by decide : 0 < 4) h a K → ¬MetricHeat.Decreasing h a (K t) := by
  obtain ⟨V,h⟩ := MetricHeat.coordinates_exist (by decide : 0 < 4)
  refine ⟨specialOrthogonal 6 _,universal.1,onto,is_covering,V,h,local_distance h,
    MetricHeat.intrinsic_heat _ h,fun t ht =>
    ⟨MetricHeat.rise le_rfl h ht,fun a K hk hm => ?_⟩⟩
  exact (by decide : ¬4 ≤ 3) ((SmallRanks.any_kernel (by decide) ht h a hk).1.mp hm)
end
end HeatKernel.FirstFoot.Cover
