/-
Almost everywhere differentiability for a locally Lipschitz map by exhausting the space by closed balls.
-/
import PolarHeat.WeightedDivergence
import Mathlib.Analysis.Calculus.Rademacher

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

lemma ae_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a : V → F} (ha : LocallyLipschitz a) :
    ∀ᵐ x ∂(volume : Measure V), DifferentiableAt ℝ a x := by
  have h (n : ℕ) : ∀ᵐ x ∂(volume : Measure V), ‖x‖ < n → DifferentiableAt ℝ a x := by
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0:V) n) ha.locallyLipschitzOn
    filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx h
    have hm : closedBall (0:V) n ∈ 𝓝 x := closedBall_mem_nhds_of_mem (by simpa using h)
    exact (hx (mem_of_mem_nhds hm)).differentiableAt hm
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hx n hn

end
end PolarHeat.Chamber
