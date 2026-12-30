/-
Strict order for the positive forms and the fixed complete geodesic on excluded coroot forms.
-/
import PolarHeat.IntrinsicPolarAnalysis
import PolarHeat.ClassicalGeodesic
import PolarHeat.IrreducibleRise

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

open PDE

omit [MeasurableSpace X] [BorelSpace X] in
theorem FixedRise.bounded (h : FixedRise K) : BddAbove (timesOf K) := by
  obtain ⟨γ,_,hg,_,T,_,hh⟩ := h
  refine ⟨T,?_⟩
  intro t ht
  by_contra! hn
  obtain ⟨d,hd,h₁⟩ := hh t hn.le
  have hm := ht.2 γ hg
  rw [← h₁.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 1 (by simp))] at hd
  exact hd.not_ge hm.derivWithin_nonpos

/-- Direct consequences in geometric polar coordinates. On the coroot
lattice the late-time test and the fixed geodesic need no face expansion. -/
theorem Symmetric.polar_order (s : Symmetric E X) (k : HeatKernel E μ K) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Coordinates E g ∧ PolarAnalysis g ∧
      (PositiveForm Q Λ → Strict K) ∧
      ∀ c : Cartan Q, (c.Listed Λ → Strict K) ∧
        (Λ = corootSpan Q → (ArbitrarilyLate K ↔ c.Listed Λ) ∧ (¬c.Listed Λ → FixedRise K)) := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨W,h₁,h₂,h₃,J,h₄,Q,Λ,g,hx,hg,a,d⟩ := s.polar x
  obtain ⟨p⟩ := s.resolved k
  have hp : PositiveForm Q Λ → Strict K := fun h => h.order (p.spectrum g.D) (d k)
  refine ⟨W,h₁,h₂,h₃,J,h₄,Q,Λ,g,hx,hg,a,hp,?_⟩
  intro c
  have hl (hc : c.Listed Λ) := hp (c.positive hg.central hc)
  refine ⟨hl,?_⟩
  intro he
  have hr (hn : ¬c.Listed Λ) : FixedRise K :=
    s.fixed k (a.late hg.central (fun h => (h he).elim) (s.canonical k) hn)
  refine ⟨?_,hr⟩
  rw [late_iff]
  exact ⟨fun hh => Classical.byContradiction fun hn => hh (hr hn).bounded,
    fun hh => Classification.unbounded_of_all (hl hh)⟩
end
end PolarHeat.Riemann
