/-
Construct the local heat trial from the transvection exponential at every pole.
-/
import PolarHeat.ExponentialGauss
import PolarHeat.RegularWindow
import PolarHeat.WindowTrial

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

open Geometry Submodule
attribute [local instance] tangentFinite

theorem window :
    ∃ g U, Window E (R.Exp h x) g U := by
  refine Parameters.around (R.Exp_smooth h x) ?_ (R.induced_origin h x) (R.gauss h x) ?_
  · rfl
  filter_upwards [R.distance_near h x] with w hw
  rw [R.Exp_zero,dist_comm,hw]

theorem trials (n : ℕ) (hn : halfDim (TangentSpace 𝓘(ℝ,E) x) < n) :
    ∃ (g : TangentSpace 𝓘(ℝ,E) x → Form (TangentSpace 𝓘(ℝ,E) x))
      (U : Set (TangentSpace 𝓘(ℝ,E) x)) (χ : TangentSpace 𝓘(ℝ,E) x → ℝ) (r C : ℝ),
      Window E (R.Exp h x) g U ∧ Truncation χ ∧ tsupport χ ⊆ U ∧
      LocalTrial E x (Window.push (R.Exp h x) U (cutoff g χ (n+1)))
        (Window.push (R.Exp h x) U (defectTerm g χ (n+1)))
        (halfDim (TangentSpace 𝓘(ℝ,E) x)) r C n := by
  obtain ⟨g,U,w⟩ := R.window h x
  obtain ⟨χ,hs⟩ := w.bump
  obtain ⟨r,C,hc⟩ := w.trial (truncation_bump χ) hs hn
  rw [R.Exp_zero h x] at hc
  exact ⟨g,U,χ,r,C,w,truncation_bump χ,hs,hc⟩
end Reflections

end
end PolarHeat.Riemann
