/-
Check the moving normal-coordinate trial against the abstract dual heat evolution.
-/
import PolarHeat.StrongTrial
import PolarHeat.StrongForcing
import PolarHeat.DualDuhamel
import PolarHeat.WeakCompactExistence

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
variable [FiniteDimensional ℝ E]
variable [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]

open Diffusion
include b

theorem test_profile (hn : halfDim E < n) (ha : a ∈ S) :
    TestCurve (generator E X) (profile G F r χ (n+1) a) (defect G F r χ (n+1) a) := by
  obtain ⟨R,C,h⟩ := (b.window a ha).trial b.cutoff b.support hn
  have q : Trial E (trial G F r χ (n+1) a) (force G F r χ (n+1) a) := h.toTrial
  refine ⟨b.defect_continuous (by push_cast;linarith) ha,?_⟩
  intro s hs
  have hv : profile G F r χ (n+1) a s = ⟨_,q.time hs⟩ :=
    ContinuousMap.ext (congrFun (b.profile_apply hs ha _))
  refine ⟨⟨⟨_,q.time hs⟩,q.twice s hs⟩,hv,?_⟩
  have ht := (b.profile_time hs ha (n+1)).hasDerivAt
  apply ht.congr_deriv
  ext y
  have hy := (ContinuousMap.evalCLM ℝ (M:=ℝ) y).hasFDerivAt.comp_hasDerivAt s ht
  have he : (ContinuousMap.evalCLM ℝ (M:=ℝ) y) ∘ profile G F r χ (n+1) a =ᶠ[𝓝 s]
      fun v => trial G F r χ (n+1) a v y := by
    filter_upwards [lt_mem_nhds hs] with v hv using congrFun (b.profile_apply hv ha _) y
  have hd : ⇑(defect G F r χ (n+1) a s) = force G F r χ (n+1) a s := by
    have hc : Continuous (fun y => if 0 < s then force G F r χ (n+1) a s y else 0) := by
      simpa only [if_pos hs] using q.force hs
    unfold defect Vary.pack
    rw [dif_pos hc]
    funext z
    exact if_pos hs
  rw [ContinuousMap.add_apply,hd]
  exact (hy.congr_of_eventuallyEq he.symm).unique (q.equation s hs y)

end Patch
end Moving
end
end PolarHeat.Riemann
