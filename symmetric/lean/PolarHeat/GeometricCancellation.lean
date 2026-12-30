/-
The complete B3 calculation on the intrinsic maximal flat, assuming only its frame and weighted root data.
-/
import PolarHeat.CancellationCoefficient
import PolarHeat.RootTransportAll
import PolarHeat.ManifoldWholeFace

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

open Deck
variable {z v : V}
include q

open Real Geometry Module

open Stratum

open ClassicalType

theorem Restricted.cancellation (hs : SimplyConnectedSpace X) {r : ℝ} {f : Fin 3 → V}
    (hf : Chart r f) (hr : Rows Q (rescale r ∘ f) 2 0 1) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let x := point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/r + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) := by
  intro G x d
  have h := q.star_flow s k ((q.simply_iff s).mp hs)
  have a : ClassicalType.Family (n := 2) r 2 0 1 f Q :=
    ⟨hf,⟨by decide,fun _ => .inl (by norm_num),fun _ _ _ => rfl⟩,by norm_num,
      le_rfl,one_pos,hr⟩
  have b := a.model h.central
  have e := b.nine_line h.central.toSimple
  obtain ⟨c,p,hc,hp,-⟩ := Stratum.formula h e
  refine ⟨fun y hy => b.transport_all h.central h.transport hy,e,?_,b.zero_sum h.central.toSimple,
    ⟨c,p,hc,hp,b.exact_derivative h hc hp⟩,b.cancelled_slope h⟩
  unfold x d
  rw [b.slope (by decide) (by decide) (by decide)]
  norm_num
end
end PolarHeat.Riemann
