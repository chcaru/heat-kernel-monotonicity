/-
Evaluate the intrinsic Laplacian at the origin in any resolving family of tangent vectors.
-/
import PolarHeat.NormalOrigin
import PolarHeat.WindowEquation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)

include w
theorem center_trace {ι : Type} [Fintype ι] {e : ι → T}
    (he : Resolves (innerSL ℝ) e) {u : X → ℝ} (hu : Twice E u) :
    laplacian E u (φ 0) = ∑ i, second (u ∘ φ) 0 (e i) (e i) := by
  have hp := w.domain.mem_nhds w.origin
  have hi : g =ᶠ[𝓝 0] induced E φ := Filter.mem_of_superset hp (fun _ hz => w.pull hz)
  have hr : ∀ᶠ a in 𝓝 0, g a a = innerSL ℝ a :=
    Filter.mem_of_superset hp (fun y hy => w.radial y hy)
  have ha : Resolves (g 0) e := by rw [w.normalized.origin]; exact he
  rw [(w.regular w.origin).trace w.smooth w.normalized.smooth.contDiffAt hi (hu _),
    delta,ha.pair (w.normalized.positive 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cov_apply,w.normalized.first_zero hr]
  simp
end Window
end
end PolarHeat.Riemann
