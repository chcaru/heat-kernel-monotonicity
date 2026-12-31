/-
Smoothness of rotations can be checked in the real matrices, for arbitrary parameter manifolds.
-/
import PolarHeat.ConnectedRotations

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

lemma recover {F Z Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Z] [TopologicalSpace Y] [ChartedSpace Z Y]
    {J : ModelWithCorners ℝ F Z} {f : Y → X}
    (hf : ContMDiff J 𝓘(ℝ,Mat ι) ∞ (read a ∘ f)) :
    ContMDiff J 𝓘(ℝ,Alg ι) ∞ f := by
  haveI := m.compact
  have hc : Continuous f :=
    (m.smooth.continuous.isClosedEmbedding m.inj).isEmbedding.continuous_iff.mpr hf.continuous
  intro y
  obtain ⟨g,hg,hU⟩ := m.inverse (f y)
  apply (hg.comp y (hf y)).congr_of_eventuallyEq
  filter_upwards [(hc.tendsto _).eventually hU] with z hz using hz.symm

omit m [MetricSpace X] [ChartedSpace (Alg ι) X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)] in
lemma read_inv (x : SO ι) : read a (a.symm x) = x.val := by rw [read,a.apply_symm_apply]

omit m [MetricSpace X] [ChartedSpace (Alg ι) X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)] in
lemma read_roundtrip (x : X) : a.symm (a x) = x := a.symm_apply_apply x

theorem smooth_exp : ContMDiff 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) ∞ (a.symm ∘ expo) := by
  apply m.recover
  simp only [Function.comp_def,read_inv,exp_val]
  exact contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp (skew ι).subtypeL.contDiff)

end Model

end
end PolarHeat.RotationGroup
