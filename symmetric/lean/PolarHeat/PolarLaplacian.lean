/-
The intrinsic radial Laplacian for every twice differentiable isotropy-invariant function.
-/
import PolarHeat.OrbitExtension
import PolarHeat.AngularTrace
import PolarHeat.CenterTrace
import PolarHeat.ExponentialTrial
import PolarHeat.RealizedMetricRoots
import PolarHeat.LaplacianIsometry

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

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry PDE SymmetricPair

theorem angular_laplacian {f : X → ℝ} (hd : Twice E f)
    (hi : ∀ A ∈ (R.pair h x).k, ∀ t y, f ((R.orbit h x).move (flow A t) y) = f y)
    (u : F) (hu : Free ((R.pair h x).roots hf) u) :
    laplacian E f (R.Exp h x u) =
      radialOp ((R.pair h x).roots hf) (f ∘ (R.orbit h x).chart F) u := by
  let M := R.pair h x
  let q := R.orbit h x
  have hinv : q.Invariant f := by
    exact ⟨hd.extend h,hi⟩
  let e := q.move (M.travel u)
  have ht := Change.twice E E e hd
  have h₁ : ContDiff ℝ 2 (q.centered f u) := ht.comp (R.Exp_smooth h x)
  have h₂ : ContDiff ℝ 2 (f ∘ q.chart F) := hd.comp ((R.Exp_smooth h x).comp
    (contMDiff_iff_contDiff.mpr F.subtypeₗᵢ.contDiff))
  have he : e (R.Exp h x 0) = R.Exp h x u := by
    rw [R.Exp_zero h]
    rfl
  obtain ⟨g,U,w⟩ := R.window h x
  rw [← he,← Change.laplace E E e _ hd,w.center_trace (M.trace_family hf) ht]
  exact hinv.radial_trace hf u hu h₁ h₂

theorem radial_laplacian {f : X → ℝ} (hd : Twice E f)
    (hi : ∀ e : X ≃ᵢ X, e x = x → ∀ y, f (e y) = f y)
    (u : F) (hu : Free ((R.pair h x).roots hf) u) :
    laplacian E f (R.Exp h x u) =
      radialOp ((R.pair h x).roots hf) (f ∘ (R.orbit h x).chart F) u := by
  refine R.angular_laplacian h x hf hd (fun A ha t => hi _ ?_) u hu
  let q := R.orbit h x
  have hU := (R.pair h x).K_path ha t
  change q.move (flow A t) q.o = q.o
  exact q.inj (by rw [q.action hU.1,q.center,hU.2])
end Reflections

end
end PolarHeat.Riemann
