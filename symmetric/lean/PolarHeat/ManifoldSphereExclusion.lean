/-
Finite exceptions and a complete fixed rising geodesic from the explicit even-flip spectral calculation.
-/
import PolarHeat.ManifoldSphereTerms
import PolarHeat.IntrinsicClassification
import PolarHeat.IntrinsicOrder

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

omit q in
theorem Symmetric.finite_of_fixed (h : FixedRise K) : {t | Good K t}.Finite := by
  by_contra hn
  exact late_iff.mp ((List.TFAE.out (s.classification k) 3 0).mp (infinitely_iff.mpr hn)) h.bounded

theorem Restricted.sphere_failure (h : ClassicalType.Weights r 0 u f Q)
    (hu : 1 ≤ u) (hl : Λ = even f) (hn : 2 ≤ n) :
    {t | Good K t}.Finite ∧ FixedRise K := by
  obtain ⟨ha,hb,he⟩ := ClassicalType.two hn
  obtain ⟨_,_,_,_,_,_,_,_,hw⟩ := q.sphere_terms s k h hu hl hn ha hb he
  obtain ⟨w,hw⟩ := hw.exists
  obtain ⟨z,_,_,hg,hm,hp,hr⟩ := hw
  obtain ⟨T,ht⟩ := eventually_atTop.1 hr
  have H : FixedRise K :=
    ⟨_,by rw [hg.speed hm];exact hg,hm,hp,max T 1,lt_of_lt_of_le one_pos (le_max_right _ _),
      fun t h' => ht t ((le_max_left _ _).trans h')⟩
  exact ⟨s.finite_of_fixed k H,H⟩
end
end PolarHeat.Riemann
