/-
Recover smooth maps from their matrix entries. Apply this to the horizontal exponential.
-/
import PolarHeat.TwistedModel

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

lemma exp_val (r : Twist S) (v : S) : (travel r v).val.val = exp v.val := rfl

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

lemma recover {F Z Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Z] [TopologicalSpace Y] [ChartedSpace Z Y]
    {J : ModelWithCorners ℝ F Z} {f : Y → X}
    (hf : ContMDiff J 𝓘(ℝ,Mat ι) ∞ (read a ∘ f)) :
    ContMDiff J 𝓘(ℝ,S) ∞ f := by
  haveI := m.compact
  have hc : Continuous f :=
    (m.smooth.continuous.isClosedEmbedding m.inj).isEmbedding.continuous_iff.mpr hf.continuous
  intro y
  obtain ⟨g,hg,hU⟩ := m.inverse (f y)
  apply (hg.comp y (hf y)).congr_of_eventuallyEq
  filter_upwards [(hc.tendsto _).eventually hU] with z hz using hz.symm

omit m [MetricSpace X] in
lemma read_inv (x : r.Space) : read a (a.symm x) = x.val.val := by rw [read,a.apply_symm_apply]

omit m [MetricSpace X] in
lemma read_roundtrip (x : X) : a.symm (a x) = x := a.symm_apply_apply x

theorem smooth_exp : ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,S) ∞ (a.symm ∘ travel r) := by
  apply m.recover
  simp only [Function.comp_def,read_inv,exp_val]
  exact contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp S.subtypeL.contDiff)

end Model

end Twist

end
end PolarHeat.RotationGroup
