/-
Transfer the full orbit differential back to the Riemannian exponential, with its intrinsic squared norm.
-/
import PolarHeat.GeometricOrbit
import PolarHeat.JacobiNorm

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

theorem embedded_derivative (w : TangentSpace 𝓘(ℝ,E) x) :
    D (b := b) (R.Exp h x v)
      (mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) v w) =
      fderiv ℝ (R.pair h x).point v w := by
  have he := mfderiv_comp v ((h.smooth (R.Exp h x v)).mdifferentiableAt (by simp))
    (((R.Exp_smooth h x) v).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have hi : b ∘ R.Exp h x = (R.pair h x).point := funext (R.Exp_image h x)
  rw [hi] at he
  exact (DFunLike.congr_fun he w).symm

theorem transport (w u : TangentSpace 𝓘(ℝ,E) x)
    (hd : fderiv ℝ (R.pair h x).point v w =
      (R.pair h x).travel v ((R.pair h x).P u (R.pair h x).o)) :
    mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) v w =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (R.shift h x v) x u := by
  apply h.D_inj (R.Exp h x v)
  rw [R.embedded_derivative h,hd]
  exact (show (R.pair h x).travel v ((R.pair h x).P u (R.pair h x).o) =
      h.rep (R.shift h x v) (D (b := b) x u) by
        rw [R.shift_rep,← R.P_action h x u]
        rfl).trans (h.D_equivariant (isometry_smooth _) x u)

theorem jacobi {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)] (u : F)
    (w : TangentSpace 𝓘(ℝ,E) x) :
    ‖mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) u w‖^2 =
      ((R.pair h x).frame hf).form u w := by
  let M := R.pair h x
  have he := R.transport h x u w (M.jacobi hf u w) (M.d_point hf u w)
  have hi := Change.differential E E (R.shift h x u) x (M.jacobi hf u w) (M.jacobi hf u w)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
  rw [he]
  exact hi.trans (M.jacobi_norm hf u w)

end Reflections

end
end PolarHeat.Riemann
