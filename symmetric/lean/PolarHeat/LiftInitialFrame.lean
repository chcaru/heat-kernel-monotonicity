/-
The lifted exponential has the same norm on all derivatives and a full isometric initial frame.
-/
import PolarHeat.LiftExponential
import PolarHeat.LiftAtPoint

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable {D : Submodule ℤ V}

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X} (c : SmoothCover E p)
    {s₀ : X → X} (d : FlatLift p (q.expo ∘ q.J.axis) s₀ D)

variable {g : q.J.E → Y} (hg : ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) ∞ g)
    (hp : p ∘ g = q.expo)
include c hg hp

theorem Restricted.lift_norm (v w : q.J.E) :
    ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) g v w‖ =
      ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo v w‖ := by
  rw [← hp,mfderiv_comp v ((c.tangent.smooth _).mdifferentiableAt (by simp))
    ((hg v).mdifferentiableAt (by simp))]
  exact (c.tangent.speed _ _).symm

theorem Restricted.lift_initial :
    ∃ A : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (g 0),
      ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) g 0 w = A w := by
  let D := mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) g 0
  obtain ⟨A,hA⟩ := q.initial
  have hn (w : q.J.E) : ‖D w‖ = ‖w‖ := by
    unfold D
    rw [q.lift_norm c hg hp,hA,A.norm_map]
  let B : q.J.E →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (g 0) := ⟨D.toLinearMap,hn⟩
  have hs : Function.Surjective B := by
    intro u
    obtain ⟨z,hz⟩ := A.surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p (g 0) u)
    refine ⟨z,c.injective _ ?_⟩
    have he := (hA z).trans hz
    have hd := mfderiv_comp (0:q.J.E) ((c.tangent.smooth (g 0)).mdifferentiableAt (by simp))
      ((hg 0).mdifferentiableAt (by simp))
    have ht := DFunLike.congr_fun hd z
    rw [hp] at ht
    exact ht.symm.trans he
  exact ⟨LinearIsometryEquiv.ofSurjective B hs,fun _ => rfl⟩
end
end PolarHeat.Riemann
