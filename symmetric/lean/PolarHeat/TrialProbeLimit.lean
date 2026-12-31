/-
For every positive functional the Gaussian probe and the moving trial have the same small-time limit.
-/
import PolarHeat.ProbeMultiplierLimit
import PolarHeat.ProbeCancellation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
open Diffusion
variable {J : Type*} {q : Filter J} {u : J → E} {v : J → X} {ε : J → ℝ}
variable [CompactSpace X]
include b

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem center_limit (ha : a ∈ S) (hc : a ∈ (chartAt E x).target) (hu : Tendsto u q (𝓝 a)) :
    Tendsto (fun i => F (u i) 0) q (𝓝 (F a 0)) := by
  rw [b.base a ha]
  apply (((chartAt E x).continuousAt_symm hc).tendsto.comp hu).congr'
  filter_upwards [hu.eventually (b.domain.mem_nhds ha)] with i hi
  exact (b.base _ hi).symm

theorem trial_relative (n : ℕ) (ha : a ∈ S) (hc : a ∈ (chartAt E x).target)
    (hu : Tendsto u q (𝓝 a))
    (he : Tendsto ε q (𝓝[>] 0)) :
    Relative (fun j => profile G F r χ n (u j) (ε j))
      (fun j => probe (halfDim E) (ε j) (F (u j) 0)) q := by
  refine relative _ he (b.center_limit ha hc hu)
    (k:=fun j y => multiplier G F r χ n (u j) (ε j) y - 1)
    (K:=fun y => multiplier G F r χ n a 0 y - 1) (fun y =>
      (b.multiplier_limit n ha (hu.comp tendsto_fst) tendsto_snd
        ((he.mono_right nhdsWithin_le_nhds).comp tendsto_fst)).sub_const _) ?_ ?_
  · rw [b.multiplier_diag ha,sub_self]
  filter_upwards [he.eventually self_mem_nhdsWithin,hu.eventually
    (b.domain.mem_nhds ha)] with j hj hj' y
  rw [b.profile_apply hj hj',b.factor_probe hj']
  ring

end Patch
end Moving
end
end PolarHeat.Riemann
