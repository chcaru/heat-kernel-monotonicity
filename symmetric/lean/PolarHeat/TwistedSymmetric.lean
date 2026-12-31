/-
The compact orbit is globally symmetric. The point symmetry at x is matrix reversal about x.
-/
import PolarHeat.TwistedReversal

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
namespace Twist
variable {r : Twist S}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

lemma motion {f : X → X} (A : Mat ι →L[ℝ] Mat ι)
    (he : ∀ x, read a (f x) = A (read a x)) : ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,S) ∞ f := by
  apply m.recover
  rw [show read a ∘ f = A ∘ read a from funext he]
  exact (contMDiff_iff_contDiff.mpr A.contDiff).comp m.smooth

omit m [MetricSpace X] [ChartedSpace S X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)] in
lemma reverse_read (x y : X) :
    read a (a.symm (reverse (a x) (a y))) = reversal (a x).val (read a y) := by
  rw [read,a.apply_symm_apply,reverse_val,reversal_eq,read,← inv_val]
  rfl

lemma at_point (x : X) : ∃ s : X ≃ᵢ X, AtPoint S x s ∧
    ∀ y, a (s y) = reverse (a x) (a y) := by
  let f := fun y => a.symm (reverse (a x) (a y))
  have he (y) : read a (f y) = reversal (a x).val (read a y) := reverse_read (a := a) x y
  have hi : Function.Involutive f := by
    intro y;apply a.injective
    apply Subtype.ext
    simp [f,reverse_val,_root_.mul_assoc]
  have hf : f x = x := by
    apply a.injective
    apply Subtype.ext
    simp [f,reverse_val]
  haveI := m.distance
  obtain ⟨s,hs,hd⟩ := m.toInduced.involution (m.motion _ he) he (reversal_norm (a x).val)
    hi hf (m.tangent_neg x)
  exact ⟨s,hd,fun y => by rw [congrFun hs y];exact a.apply_symm_apply _⟩

theorem symmetric : Symmetric S X where
  compact := m.compact
  connected := m.connected
  manifold := m.manifold
  distance := m.distance
  tensor := m.tensor
  continuous := m.continuous
  symmetries x := (m.at_point x).imp fun _ h => h.1

end Model

end Twist

end
end PolarHeat.RotationGroup
