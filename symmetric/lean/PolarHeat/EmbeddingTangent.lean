/-
The differential of the full embedding is injective and intertwines isometry differentials.
-/
import PolarHeat.TangentArc
import PolarHeat.IsometryAction

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open Riemann

def D (x : X) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] H :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b x

include h in
theorem D_inj (x : X) : Function.Injective (D (E := E) (b := b) x) := by
  obtain ⟨g,hg,hU⟩ := h.inverse x
  have he : g ∘ b =ᶠ[𝓝 x] id := hU
  have hi := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    ((h.smooth x).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hi
  intro v w h
  exact (DFunLike.congr_fun hi v).trans ((congrArg
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) g (b x)) h).trans (DFunLike.congr_fun hi w).symm)

theorem D_equivariant {e : X ≃ᵢ X} (he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e)
    (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    h.rep e (D (b := b) x v) = D (b := b) (e x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x v) := by
  have hi : h.rep e ∘ b = b ∘ e := funext (h.apply e)
  have hr : MDifferentiableAt 𝓘(ℝ,H) 𝓘(ℝ,H) (h.rep e) (b x) :=
    mdifferentiableAt_iff_differentiableAt.mpr (h.rep e).differentiableAt
  have hc := mfderiv_comp x hr ((h.smooth x).mdifferentiableAt (by simp))
  rw [hi,mfderiv_comp x ((h.smooth _).mdifferentiableAt (by simp))
    ((he x).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    (h.rep e).fderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

end
end PolarHeat.Representation.Full
