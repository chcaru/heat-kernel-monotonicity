/-
All hypotheses on the translation action and the identification of the flat profile are consequences.
-/
import PolarHeat.LaplaceData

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

variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]


def onFlat (T : Transvection M) (K : ℝ → X → X → ℝ) (t : ℝ) (x : V) :=
  K t T.pole (T.chart x)

namespace LaplaceData
attribute [local instance] normed hilbert finite
variable (p : LaplaceData μ K) (D : RadialMetric R T)

include D in
omit [MeasurableSpace X] [BorelSpace X] in
lemma profile (h : Canonical K) {t : ℝ} (ht : 0 < t) :
    M.Profile (K t) (onFlat T K t) := by
  intro a g hg x
  obtain ⟨e,rfl⟩ := D.conjugate _ _ hg
  have ha := M.center _ _ hg
  rw [Function.comp_apply,M.center _ _ T.mem] at ha
  rw [← ha,Function.comp_apply,h.invariant e t ht];rfl

variable [FiniteDimensional ℝ V]

def spectrum : SpectralSpace M μ K (onFlat T K) where
  level := p.level
  fiber := p.fiber
  resolution := p.resolution
  geometry := p.geometry
  source := p.source T.S M.joining
  translation := D.action
  symmetry := by
    have hi (v : V) (t : ℝ) (ht : 0 < t) (a b : X) :
        K t (D.action.move v a) (D.action.move v b) = K t a b :=
      (p.canonical T.S M.joining).invariant (T.shift v) t ht a b
    exact ⟨D.is_action,fun i => (p.geometry.dirichlet i).regular D.is_action
      (fun v => p.geometry.gram (hi v) i),hi⟩
  pole := T.pole
  axis := by
    simp only [D.at_pole]
    exact T.mem
  profile _ ht := profile D (p.canonical T.S M.joining) ht

end LaplaceData
end
end PolarHeat
