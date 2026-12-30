/-
The transvections supply smooth one-parameter isometry groups acting on exponential coordinates.
-/
import PolarHeat.MetricWindow
import PolarHeat.TranslationExponential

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

/-- A one-parameter group of isometries acting smoothly on the parameters. -/
structure Motion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (φ : T → X) where
  e : ℝ → X ≃ᵢ X
  zero : ∀ y, e 0 y = y
  add : ∀ r s y, e (r+s) y = e r (e s y)
  continuous : Continuous (fun z : ℝ × X => e z.1 z.2)
  smooth : ContMDiff 𝓘(ℝ,ℝ × T) 𝓘(ℝ,E) ∞ (fun z : ℝ × T => e z.1 (φ z.2))

lemma continuous_group {Y : Type} [MetricSpace Y] {e : ℝ → Y ≃ᵢ Y}
    (h : ∀ y, Continuous (fun t => e t y)) : Continuous (fun z : ℝ × Y => e z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,y⟩
  refine Metric.continuousAt_iff.mpr ?_
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp ((h y).continuousAt (x := s)) _ (half_pos he)
  refine ⟨min δ (ε/2),lt_min hδ (half_pos he),?_⟩
  rintro ⟨r,x⟩ hx
  rw [Prod.dist_eq] at hx
  have ha := max_lt_iff.mp hx
  have hh := dist_triangle (e r x) (e r y) (e s y)
  rw [(e r).dist_eq] at hh
  exact hh.trans_lt ((add_lt_add (lt_min_iff.mp ha.2).2
    (hd (lt_min_iff.mp ha.1).1)).trans_eq (add_halves ε))
end
end PolarHeat.Riemann
open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

def drift : Motion E (R.Exp h x) where
  e t := h.move (flow (R.P h x v) t)
  zero y := by rw [flow,zero_smul,NormedSpace.exp_zero,h.move_one]
  add := h.orbit_add (R.P_mem h x v)
  continuous := continuous_group fun y => (h.orbit_smooth (R.P_mem h x v) y).continuous
  smooth := by
    apply h.move_smooth _ (fun y => h.member (R.P_mem h x v) y.1)
      ((R.Exp_smooth h x).comp (contMDiff_iff_contDiff.mpr contDiff_snd))
    exact contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp (contDiff_fst.smul contDiff_const))
end Reflections

end
end PolarHeat.Riemann
