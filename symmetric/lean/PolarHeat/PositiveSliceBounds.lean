/-
Bound the solution and its time derivative on every closed strip away from zero.
-/
import PolarHeat.SliceIncrements

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] {U V : ℝ → X → ℝ} {a b t s C : ℝ}

namespace Solution
variable (h : Solution E U)
include h

theorem after_slice (ha : 0 < a) :
    ∃ C : ℝ, ∀ s ≥ a, ∀ x, |U s x| ≤ C ∧ |laplacian E (U s) x| ≤ C := by
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h.slice le_rfl).continuousOn
  obtain ⟨C,hc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (h.twice a ha).continuous_laplacian.continuousOn
  have hb' (x) := abs_le.mp (show |U 0 x| ≤ B from hb x (Set.mem_univ _))
  have hc' (x) : |laplacian E (U a) x| ≤ C := hc x (Set.mem_univ _)
  refine ⟨max B C,fun s hs x => ⟨le_max_of_le_left ?_,le_max_of_le_right ?_⟩⟩
  · have hp := ha.le.trans hs
    exact abs_le.mpr ⟨(constant (-B)).compare h (fun y => (hb' y).1) hp x,
      h.compare (constant B) (fun y => (hb' y).2) hp x⟩
  have hd := h.equation s (ha.trans_le hs) x
  have hx := (hasDerivAt_id' s).mul_const C
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, |U (s+t) x - U s x| ≤ t*C :=
    by filter_upwards [self_mem_nhdsWithin] with t ht using h.increments ha hc' hs
        (Set.mem_Ioi.mp ht).le x
  have hl := right_nonpos (hd.sub hx) (by
    filter_upwards [ht] with t hh
    dsimp
    linarith [(abs_le.mp hh).2])
  have hr := right_nonpos (hx.neg.sub hd) (by
    filter_upwards [ht] with t hh
    dsimp
    linarith [(abs_le.mp hh).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end Solution
end
end PolarHeat.Riemann
