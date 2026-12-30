/-
The trial has a joint coordinate formula on a fixed ball and both terms vanish outside a smaller one.
-/
import PolarHeat.MovingPatch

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
include b

theorem near (ha : a ∈ S) (hy : y ∈ ball x d) (f : ℝ → E → ℝ) (s : ℝ) :
    Window.push (F a) (ball 0 r) f s y = f s (Z (a,chartAt E x y)) := by
  obtain ⟨hv,he,_⟩ := b.log a ha y hy
  exact (congrArg (Window.push (F a) (ball 0 r) f s) he.symm).trans
    ((b.window a ha).value hv f s)

theorem far [FiniteDimensional ℝ E] (ha : a ∈ S) (hy : d/2 < dist y x) (n : ℕ) (s : ℝ) :
    Window.push (F a) (ball 0 r) (Geometry.cutoff (G a) χ n) s y = 0 ∧
    Window.push (F a) (ball 0 r) (defectTerm (G a) χ n) s y = 0 := by
  by_cases he : y ∈ F a '' ball 0 r
  · obtain ⟨u,hu,rfl⟩ := he
    have ho : u ∉ tsupport χ := by
      intro hi
      have hh := b.close hi
      rw [mem_ball,dist_zero_right] at hh
      have ht := dist_triangle (F a u) (F a 0) x
      rw [(b.window a ha).distance u hu] at ht
      linarith [b.small a ha]
    rw [(b.window a ha).value hu,(b.window a ha).value hu]
    exact cutoff_off (notMem_tsupport_iff_eventuallyEq.mp ho)
  simp only [Window.push,if_neg he,and_self]
end Patch
end Moving
end
end PolarHeat.Riemann
