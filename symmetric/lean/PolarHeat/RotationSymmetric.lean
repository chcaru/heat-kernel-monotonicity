/-
Global Riemannian symmetry of the rotation group with the induced intrinsic metric.
-/
import PolarHeat.RotationReversal

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace (Alg ι) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)]
    {a : X ≃ SO ι}

namespace Model
variable (m : Model a)
include m

lemma motion {f : X → X} (A : Mat ι →L[ℝ] Mat ι)
    (he : ∀ x, read a (f x) = A (read a x)) : ContMDiff 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) ∞ f := by
  apply m.recover
  rw [show read a ∘ f = A ∘ read a from funext he]
  exact (contMDiff_iff_contDiff.mpr A.contDiff).comp m.smooth

lemma at_point (x : X) : ∃ s : X ≃ᵢ X, AtPoint (Alg ι) x s ∧
    ∀ y, a (s y) = a x * (a y)⁻¹ * a x := by
  let f := fun y => a.symm (a x * (a y)⁻¹ * a x)
  have he (y) : read a (f y) = reversal (a x) (read a y) := by
    rw [reversal_eq,read,read]
    simp only [f,a.apply_symm_apply,← inv_val]
    rfl
  have hi : Function.Involutive f := by
    intro y;apply a.injective
    simp [f,mul_assoc]
  have hf : f x = x := by simp [f]
  haveI := m.distance
  obtain ⟨s,hs,hd⟩ := m.toInduced.involution (m.motion _ he) he (reversal_norm (a x))
    hi hf (m.tangent_neg x)
  exact ⟨s,hd,fun y => by rw [congrFun hs y];exact a.apply_symm_apply _⟩

theorem symmetric : Symmetric (Alg ι) X where
  compact := m.compact
  connected := m.connected
  manifold := m.manifold
  distance := m.distance
  tensor := m.tensor
  continuous := m.continuous
  symmetries x := (m.at_point x).imp fun _ h => h.1

end Model

end
end PolarHeat.RotationGroup
