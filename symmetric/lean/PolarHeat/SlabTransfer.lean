/-
Identify the bounded response with the untruncated integral whenever the time difference stays in the slab.
-/
import PolarHeat.SlabFunctional

open Filter MeasureTheory
open scoped Topology ContDiff

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X I : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace I] [CompactSpace I]
    {D : Submodule ℝ C(X,ℝ)} {G : D →ₗ[ℝ] C(X,ℝ)} {l : StrongDual ℝ C(X,ℝ)}
    {A : ℝ → StrongDual ℝ C(X,ℝ)} {T : ℝ}

namespace Evolution
variable (b : Evolution G l A) (hT : 0 ≤ T) (c d : C(I,ℝ))

def traceMap (b : Evolution G l A) (hT : 0 ≤ T) (c d : C(I,ℝ)) :
    C(Slab T X,ℝ) →L[ℝ] C(I,ℝ) :=
  (b.response hT c d).mkContinuous (‖l‖ * ‖c‖) (b.bounded hT c d)

include b
lemma transfer (f : C(Slab T X,ℝ)) (u : ℝ → C(X,ℝ))
    (he : ∀ s : Set.Icc (0:ℝ) T, u s.val = f.curry s)
    (i : I) (hc : 0 ≤ c i) (hd : c i ≤ d i) (ht : d i ≤ T) :
    b.traceMap hT c d f i = ∫ s in (0:ℝ)..c i, A s (u (d i - s)) := by
  change (∫ s in (0:ℝ)..c i, sample A hT d f i s) = _
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le hc] at hs
  have hv : d i - s ∈ Set.Icc (0:ℝ) T :=
    ⟨sub_nonneg.mpr (hs.2.trans hd),(sub_le_self _ hs.1).trans ht⟩
  have hv' : u (d i - s) = f.curry ⟨d i - s,hv⟩ := he ⟨_,hv⟩
  unfold sample
  rw [max_eq_left hs.1,Set.projIcc_of_mem hT hv,← hv']

end Evolution

end
end PolarHeat.Riemann.Diffusion
