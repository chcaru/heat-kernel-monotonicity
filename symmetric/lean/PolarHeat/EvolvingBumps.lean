/-
Reflection of every evolved distance profile on the flat, including the affine panel. Only the extra flat symmetry is needed.
-/
import PolarHeat.RestrictedEvolution
import PolarHeat.IntrinsicEnergyLaw
import PolarHeat.ExtraFromMass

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

def radialAt (p : X) (a : ℝ → ℝ) := fun y => a (dist p y)

omit s k [MeasurableSpace X] [BorelSpace X] in
lemma radial_invariant (σ : X → X ≃ᵢ X) (x : X) (a : ℝ → ℝ) :
    PoleInvariant σ x (radialAt x a) := by
  intro u hu y
  have hs : connectedIsotropy σ x ⊆
      {u | ∃ e ∈ transvections σ, e x = x ∧ u = e} :=
    connectedComponentIn_subset _ _
  obtain ⟨e,_,he,rfl⟩ := hs hu
  simpa only [radialAt,he] using congrArg a (e.dist_eq x y)

theorem Restricted.radial_mirror {a : ℝ → ℝ} (ha : Continuous a)
    {w : Mirror V} (hw : w.Allowed Λ)
    (he : Extra Q Λ (fun i => Module.finrank ℝ (q.J.root i)) w.linear) (ht : 0 < t) (v : V) :
    action μ K (radialAt (q.expo 0) a) t (q.expo (q.J.axis (w.flip v))) =
      action μ K (radialAt (q.expo 0) a) t (q.expo (q.J.axis v)) := by
  obtain ⟨B⟩ := s.reflections
  have h := q.evolution s k B.point (ha.comp (continuous_const.dist continuous_id))
    (radial_invariant B.s (q.expo 0) a)
  have hp := (h.2.1 _ ht).periodic (w.flip v) _ hw.shift
  rw [Mirror.flip,add_sub_cancel_right] at hp
  exact hp.symm.trans ((q.extra s k _ he).2.2.1 a ha t ht.le v)

end
end PolarHeat.Riemann
