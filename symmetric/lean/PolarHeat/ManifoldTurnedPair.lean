/-
The two-sphere parity quotient in the rotated chart, with the exact density, symmetry and order.
-/
import PolarHeat.ManifoldCubeLaw
import PolarHeat.TurnedDensity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

include q
open Harmonic
variable {τ : Type} {D : Spectrum V τ} {x z : V}

open ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V} {i j : Fin (n+1)}

theorem Restricted.sphere_pair {a : Fin 2 → V} {m : ℕ} (h : ClassicalType.Weights r 0 (m:ℝ) a Q)
    (hm : 0 < m) (hl : Λ = even a) :
    ClassicalType.Chart (2*r) (Spheres.turn a) ∧ Λ = cube (Spheres.turn a) ∧
    (∀ u v, entry r a (Spheres.point a u v) 0 = u+v ∧ entry r a (Spheres.point a u v) 1 = u-v ∧
      jac Q (fun i => Module.finrank ℝ (q.J.root i)) (Spheres.point a u v) =
        |Real.sin (Real.pi*(u+v)) * Real.sin (Real.pi*(u-v))| ^ m) ∧
    (∀ T, SignedAxes (Spheres.turn a) T →
      ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
        K t (q.expo 0) (q.expo (q.J.axis v))) ∧ Strict K := by
  obtain ⟨g,-,-,hg,-⟩ := q.presentation s
  have hp := hl.trans (Spheres.parity a)
  refine ⟨rotated h.toChart,hp,fun u v => ?_,fun _ ht => q.cube_symmetry s k
    (turned_mass h) hp ht,q.of_positive s k (hl.symm ▸ turned_positive h)⟩
  obtain ⟨hu,hv⟩ := entries h.toChart u v
  exact ⟨hu,hv,turned_density h (by positivity) hg.central.toSimple q.J.rank u v⟩
end
end PolarHeat.Riemann
