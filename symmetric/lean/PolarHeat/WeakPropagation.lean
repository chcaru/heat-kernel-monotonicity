/-
Differentiating the Duhamel identity in its final smoothing time gives propagation against another heat trajectory.
-/
import PolarHeat.PrimitiveTestCurve

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

variable {a b s : ℝ}

variable {k : StrongDual ℝ C(X,ℝ)} {B : ℝ → StrongDual ℝ C(X,ℝ)}
    (w : Evolution (generator E X) k B)
include ev v w

theorem Evolution.propagate (hk : Positive k) (ht : 0 ≤ t) (hs : 0 < s) :
    A t (Vary.pack (field E μ B) s) = l (Vary.pack (field E μ B) (t+s)) := by
  let a := s/2
  have ha : 0 < a := half_pos hs
  let f := primitive E μ B a
  let C := ∫ r in (0:ℝ)..t, A r (Vary.pack (field E μ B) a)
  have he : (fun ε => A t (f ε)) =ᶠ[𝓝 a] fun ε => l (f (t+ε)) - C := by
    filter_upwards [lt_mem_nhds ha] with ε hε
    exact ev.duhamel (w.primitive_test v hk ha) ht hε
  have hd := (A t).hasFDerivAt.comp_hasDerivAt a (w.primitive_deriv v hk ha ha)
  have hd' := l.hasFDerivAt.comp_hasDerivAt (t+a)
    (w.primitive_deriv v hk ha (add_pos_of_nonneg_of_pos ht ha))
  have h₁ := (hd'.scomp a ((hasDerivAt_id' a).const_add t)).sub_const C
  rw [one_smul] at h₁
  have h₂ := (hd.congr_of_eventuallyEq he.symm).unique h₁
  rw [show a+a=s by exact add_halves s,show a+(t+a)=t+s by unfold a;ring] at h₂
  exact h₂

end
end PolarHeat.Riemann.Diffusion
