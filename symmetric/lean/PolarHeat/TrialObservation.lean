/-
Observation of the free Gaussian term as the pole varies, uniformly on any compact family of positive times.
-/
import PolarHeat.StrongTrial

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [CompactSpace X]
include b

variable {l : StrongDual ℝ C(X,ℝ)} {I : Type} [TopologicalSpace I] {τ : C(I,ℝ)}

theorem observed (hτ : ∀ i, 0 < τ i) (ha : a ∈ S) (n m : ℕ) (i : I) :
    Vary.Regular ℝ m (fun u j => l (profile G F r χ n u (τ j))) a i := by
  have hh : ContDiffAt ℝ m (fun q : E × ℝ => l (profile G F r χ n q.1 q.2)) (a,τ i) :=
    l.contDiff.contDiffAt.comp _ ((b.profile_smooth (hτ i) ha n m).comp
      (f:=fun q : E × ℝ => (q.2,q.1)) (a,τ i) (contDiffAt_snd.prodMk contDiffAt_fst))
  exact ⟨τ,_,τ.continuous.continuousAt,hh,Eventually.of_forall fun _ => rfl⟩

end Patch
end Moving
end
end PolarHeat.Riemann
