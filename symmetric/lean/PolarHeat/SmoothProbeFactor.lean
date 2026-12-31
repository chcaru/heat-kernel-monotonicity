/-
Factor the cutoff trial as the intrinsic Gaussian times a coefficient extending to time zero.
-/
import PolarHeat.StrongTrial
import PolarHeat.ProbeDecay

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
open Diffusion
include b

omit b in
def multiplier (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (a : E) (t : ℝ) (y : X) :=
  Window.push (F a) (ball 0 r) (fun s v => χ v * approx (G a) n s v) t y

lemma factor_probe (ha : a ∈ S) (n : ℕ) (t : ℝ) (y : X) :
    trial G F r χ n a t y = probe (halfDim E) t (F a 0) y * multiplier G F r χ n a t y := by
  by_cases he : y ∈ F a '' ball 0 r
  · obtain ⟨v,hv,rfl⟩ := he
    rw [trial,multiplier,(b.window a ha).value hv,(b.window a ha).value hv,
      Geometry.cutoff,kernelSum,probe_eq,(b.window a ha).distance _ hv,leader_eq]
    ring
  simp [trial,multiplier,Window.push,he]

lemma multiplier_diag (ha : a ∈ S) (n : ℕ) :
    multiplier G F r χ n a 0 (F a 0) = 1 := by
  rw [multiplier,(b.window a ha).value (b.window a ha).origin,
    b.cutoff.near.self_of_nhds,approx_zero,principal_origin,one_mul]

end Patch
end Moving
end
end PolarHeat.Riemann
