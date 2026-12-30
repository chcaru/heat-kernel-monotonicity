/-
Smooth orthogonal matrices of point symmetries, intertwining all distance isometries.
-/
import PolarHeat.EmbeddingTangent
import PolarHeat.SmoothSymmetries

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

def S (x : X) : H →L[ℝ] H := h.rep (R.s x)

theorem S_mem (x : X) : R.S h x ∈ h.group := ⟨_,rfl⟩

theorem S_apply (x y : X) : R.S h x (b y) = b (R.s x y) := h.apply _ _

theorem S_fix (x : X) : R.S h x (b x) = b x := by rw [R.S_apply,(R.point x).1]

theorem involutive (x : X) : R.S h x * R.S h x = 1 := by
  apply h.ext
  intro y
  rw [mul_apply_eq_comp,R.S_apply,R.S_apply,(R.point _).2.1]
  rfl

theorem S_neg (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    R.S h x (D (b := b) x v) = -D (b := b) x v := by
  rw [S,h.D_equivariant (R.point x).2.2.1,(R.point x).2.2.2,(R.point x).1,map_neg]

theorem S_natural [CompactSpace X] (e : X ≃ᵢ X) (x : X) :
    h.rep e * R.S h x = R.S h (e x) * h.rep e := by
  apply h.ext
  intro y
  rw [mul_apply_eq_comp,mul_apply_eq_comp,R.S_apply,h.apply,h.apply,R.S_apply]
  exact congrArg b (R.metric.equivariant R.joined e x y)

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem S_smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H →L[ℝ] H) ∞ (R.S h) :=
  h.rep_smooth (Reflection.fixed R)

end Reflections

end
end PolarHeat.Riemann
