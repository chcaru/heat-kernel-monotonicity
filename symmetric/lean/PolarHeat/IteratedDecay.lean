/-
All iterated Fréchet derivatives inherit the original rate.
-/
import PolarHeat.DifferentiateDecay

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type} [MetricSpace Y]
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable [ProperSpace E] [CompactSpace Y]

theorem Decay.iterate (h : Decay U D K) (g : Growth U K) (ho : IsOpen U)
    (hc : ContinuousOn (Function.uncurry D) (Set.univ ×ˢ U)) (m : ℕ) :
    Decay U D (fun t y => iteratedFDeriv ℝ m (K t y)) := by
  induction m generalizing F with
  | zero =>
    intro P hP hS ε hε
    filter_upwards [h P hP hS ε hε] with t ht y p hp
    rw [norm_iteratedFDeriv_zero]
    exact ht y p hp
  | succ n ih =>
    have hd := ih (h.differentiate g ho hc) (g.next ho)
    intro P hP hS ε hε
    filter_upwards [hd P hP hS ε hε] with t ht y p hp
    rw [← norm_iteratedFDeriv_fderiv]
    exact ht y p hp
end Stencil
end
end PolarHeat.Geometry
