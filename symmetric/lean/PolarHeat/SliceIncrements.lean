/-
Compare time increments after a positive slice using only the equation and the weak maximum principle.
-/
import PolarHeat.ManifoldGreen
import PolarHeat.HeatStrips
import PolarHeat.ClassicalSemigroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] {U V : ℝ → X → ℝ} {a b t s C : ℝ}

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [CompactSpace X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem Twice.stationary (h : Twice E f) (t : ℝ) :
    Forced E (fun _ => f) (fun _ x => -laplacian E f x) t where
  continuous := (h.smooth.continuous.comp continuous_snd).continuousOn
  twice _ _ := h
  equation _ _ x := by simp only [add_neg_cancel]; exact hasDerivAt_const _ _

namespace Solution
variable (h : Solution E U)
include h
omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
theorem from_slice (ha : 0 < a) (hc : ∀ x, |laplacian E (U a) x| ≤ C)
    (ht : 0 ≤ t) (x : X) : |U (a+t) x - U a x| ≤ t*C := by
  have w := ((h.shift ha.le).forced t).sub ((h.twice a ha).stationary t)
  have h1 := (constant (X := X) (E := E) C).linear t
  have h2 := (constant (X := X) (E := E) (-C)).linear t
  rw [add_comm,abs_le]
  constructor
  · rw [← mul_neg]
    exact h2.compare w (by simp) (by intro s hs y; simpa using (abs_le.mp (hc y)).1)
      ht x
  exact w.compare h1 (by simp) (by intro s hs y; simpa using (abs_le.mp (hc y)).2) ht x

theorem increments (ha : 0 < a) (hc : ∀ x, |laplacian E (U a) x| ≤ C)
    (hs : a ≤ s) (ht : 0 ≤ t) (x : X) : |U (s+t) x - U s x| ≤ t*C := by
  have w := (h.shift (add_nonneg ha.le ht)).sub (h.shift ha.le)
  have hx (y) := abs_le.mp (h.from_slice ha hc ht y)
  have hl := w.compare (constant (t*C)) (by simpa using fun y => (hx y).2)
    (sub_nonneg.mpr hs) x
  have hr := (constant (-(t*C))).compare w (by simpa using fun y => (hx y).1)
    (sub_nonneg.mpr hs) x
  rw [show s-a+(a+t) = s+t by ring,sub_add_cancel] at hl hr
  exact abs_le.mpr ⟨hr,hl⟩
end Solution
end
end PolarHeat.Riemann
