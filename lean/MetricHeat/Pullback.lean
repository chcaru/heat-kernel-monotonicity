/-
A smooth map into a normed space pulls any fixed continuous bilinear
form back to a smooth section of the bundle of bilinear forms. We need
the section itself so that the metric and curve lengths can be stated
using the Riemannian bundle API.
-/
import MetricHeat.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle
open scoped Manifold

variable {E F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 160000 in
theorem smooth_flip {A : M → E →L[ℝ] F →L[ℝ] ℝ} {x : M}
    (hA : ContMDiffAt I 𝓘(ℝ,E →L[ℝ] F →L[ℝ] ℝ) ∞ A x) :
    ContMDiffAt I 𝓘(ℝ,F →L[ℝ] E →L[ℝ] ℝ) ∞ (fun y => (A y).flip) x := by
  let L : (E →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] (F →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := E →L[ℝ] F →L[ℝ] ℝ) (F := F →L[ℝ] E →L[ℝ] ℝ) L
  exact hf.contMDiff.contMDiffAt.comp x hA

theorem smooth_gram (b : F →L[ℝ] F →L[ℝ] ℝ) {A : M → E →L[ℝ] F} {x : M}
    (hA : ContMDiffAt I 𝓘(ℝ,E →L[ℝ] F) ∞ A x) :
    ContMDiffAt I 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ) ∞ (fun y => b.bilinearComp (A y) (A y)) x :=
  smooth_flip ((smooth_flip ((contMDiffAt_const (c := b)).clm_comp hA)).clm_comp hA)

variable [IsManifold I 1 M]

set_option backward.isDefEq.respectTransparency false in
def pull (I : ModelWithCorners ℝ E H) (f : M → F)
    (b : F →L[ℝ] F →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let L : E →L[ℝ] F := mfderiv I 𝓘(ℝ,F) f x
  (b.bilinearComp L L : E →L[ℝ] E →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
theorem smooth_pull {f : M → F} (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    (b : F →L[ℝ] F →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (pull I f b x)) := by
  intro x
  rw [contMDiffAt_section]
  have hd := (hf x).mfderiv_const (m := ∞) (by simp)
  refine (smooth_gram b hd).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (E →L[ℝ] ℝ) (fun y : M => TangentSpace I y →L[ℝ] ℝ) x
    ).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)] with y hy
  ext u v
  simp only [hom_trivializationAt_apply,inTangentCoordinates,ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply,Trivialization.continuousLinearMapAt_apply_of_mem _ _ hy,
    ContinuousLinearMap.bilinearComp_apply,TangentBundle.continuousLinearMapAt_model_space]
  have ht : (trivializationAt ℝ (fun _ : M => ℝ) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ ℝ :=
    Trivial.continuousLinearMapAt_trivialization _ _ _ _
  rw [ht]
  rfl

end
end HeatKernel.FirstFoot.MetricHeat
