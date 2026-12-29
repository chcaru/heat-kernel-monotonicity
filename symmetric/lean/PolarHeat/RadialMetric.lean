/-
The tangent model of the exponential and its radial Jacobi metric.
These are geometric data only and use no information about heat.
-/
import PolarHeat.JacobiFrame

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame


/-- At a regular point the exponential is open. The squared distance
of two nearby images has the squared differential as its leading
term. We use this expansion at singular points as well. -/
structure RadialMetric (R : ι → Factor V) (T : Transvection M) where
  J : JacobiFrame R
  endpoint : J.E → X
  flat : ∀ x, endpoint (J.axis x) = T.chart x
  rays : ∀ w, ∃ (e : X ≃ᵢ X) (v : V), ‖v‖ = ‖w‖ ∧
    ∀ t : ℝ, endpoint (t • w) = e (T.chart (t • v))
  openAt : ∀ x, Regular R x → ∀ U ∈ 𝓝 (J.axis x), endpoint '' U ∈ 𝓝 (T.chart x)
  jacobi : ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 (0:J.E),
    |dist (endpoint (J.axis x + v)) (T.chart x)^2 - J.form x v| ≤ ε*‖v‖^2
  conjugate : ∀ a f, f ∈ M.charts a →
    ∃ e : X ≃ᵢ X, f = e ∘ T.chart

namespace RadialMetric

variable (D : RadialMetric R T)

theorem double (w : D.J.E) :
    T.S.flip (D.endpoint w) T.pole = D.endpoint (w+w) := by
  obtain ⟨e,v,-,h⟩ := D.rays w
  have ho : e (T.chart 0) = T.pole := by
    have hu := h 0
    rw [zero_smul,zero_smul,← map_zero D.J.axis,D.flat] at hu
    exact hu.symm.trans (M.center T.pole _ T.mem)
  have h1 := h 1
  rw [one_smul,one_smul] at h1
  have h2 := h 2
  rw [two_smul,two_smul] at h2
  rw [h1,h2,← ho,← Symmetries.equivariant M.joining,LocalFlats.reflected T.mem,sub_zero]

lemma double_flat (x : V) : T.S.flip (T.chart x) T.pole = T.chart (x+x) := by
  rw [← M.center _ _ T.mem,LocalFlats.reflected T.mem,sub_zero]

end RadialMetric
end
end PolarHeat
