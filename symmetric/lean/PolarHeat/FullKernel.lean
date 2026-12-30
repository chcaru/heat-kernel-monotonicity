/-
Signed involutions of the full lattice act on the actual heat kernel at every positive time.
-/
import PolarHeat.FullStabilizer
import PolarHeat.IntrinsicExtra
import PolarHeat.IntrinsicCyclic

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
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {n : ℕ} {f : Fin (n+1) → V}
    {r u l m : ℝ}
    (q : Restricted E X Q (ClassicalType.half f)) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Harmonic ClassicalType ClassicalType.Full

include q in
theorem Restricted.full_gradient (h : ClassicalType.Family r u l m f Q) {t : ℝ} (ht : 0 < t) :
    ∃ b, Gradient f (fderiv ℝ (fun v => K t (q.expo 0) (q.expo (q.J.axis v))) (ClassicalType.Full.center f)) b := by
  obtain ⟨τ,D,law,_,he⟩ := q.bands s k
  have ha (T : V ≃ₗᵢ[ℝ] V) (hp : SignedAxes f T) (hi : T*T = 1) (x : V) :
      D.profile t (T x) = D.profile t x := by
    rw [← he t ht,← he t ht]
    exact (q.extra s k T (h.dispersion.extra law.form.toSimple q.J.rank hp hi)).2.1 t ht x
  rw [funext (he t ht)]
  refine stabilizer h.toChart (((D.regular law.periodic).smooth t ht).differentiable
    one_ne_zero _) (law.periodic t ht) (ha _ ?_ (refl_square _)) (fun i j => ha _ ?_ (refl_square _))
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    rw [reversed h.toChart]
    split
    · exact .inr rfl
    exact .inl rfl
  exact ⟨Equiv.swap i j,fun a => .inl (h.transposes i j a)⟩
end
end PolarHeat.Riemann
