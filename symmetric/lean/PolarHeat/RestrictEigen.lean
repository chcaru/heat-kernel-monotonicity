/-
Restriction of a connected-isotropy eigenfunction gives a periodic Weyl eigenfunction on the flat.
-/
import PolarHeat.PolarDescent
import PolarHeat.PolarLaplacian
import PolarHeat.OrbitEigenfunctions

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

open SymmetricPair Geometry PDE Harmonic
variable {f g : C(X,ℝ)} {r : ℝ}

theorem restrict_eigen {u : X → ℝ} (hd : Twice E u)
    (hi : (R.orbit h x).RotInvariant u) (he : ∀ y, -laplacian E u y = r * u y) :
    RadialEigen ((R.pair h x).roots hf) ((R.pair h x).periods hf) r
      (u ∘ (R.orbit h x).chart F) := by
  let M := R.pair h x
  let q := R.orbit h x
  have hs : ContDiff ℝ 2 (u ∘ q.chart F) := hd.comp ((R.Exp_smooth h x).comp
    (contMDiff_iff_contDiff.mpr F.subtypeₗᵢ.contDiff))
  refine ⟨hs,fun v z hz => congrArg u (q.period hf v z hz),hi.weyl hf,fun v hv => ?_⟩
  have hU : ∀ A ∈ M.k, ∀ t y, u (q.move (flow A t) y) = u y :=
    fun A ha t => hi ⟨_,M.fullK.path (M.K_path ha) t⟩
  rw [← R.angular_laplacian h x hf hd hU v hv,neg_eq_iff_eq_neg.mp (he _),neg_mul]
  rfl
end Reflections

end
end PolarHeat.Riemann
