/-
Take a weak solution against a continuous source on a fixed compact slab, with a parameter in the upper limit and time shift.
-/
import PolarHeat.DualDuhamel
import PolarHeat.ParametricTrial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology ContDiff

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X I : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace I] [CompactSpace I]
    {D : Submodule ℝ C(X,ℝ)} {G : D →ₗ[ℝ] C(X,ℝ)} {l : StrongDual ℝ C(X,ℝ)}
    {A : ℝ → StrongDual ℝ C(X,ℝ)} {T : ℝ}

namespace Evolution
variable (b : Evolution G l A) (hT : 0 ≤ T) (c d : C(I,ℝ))

def sample (A : ℝ → StrongDual ℝ C(X,ℝ)) (hT : 0 ≤ T) (d : C(I,ℝ))
    (f : C(Slab T X,ℝ)) (i : I) (s : ℝ) :=
  A (max s 0) (f.curry (Set.projIcc 0 T hT (d i - s)))

include b
omit [CompactSpace I] in
lemma sample_continuous (f : C(Slab T X,ℝ)) :
    Continuous (Function.uncurry (sample A hT d f)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply b.pair (w:=fun q : I × ℝ => max q.2 0) (le_max_right _ _)
  · exact tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.max continuous_const).continuousAt,
      Eventually.of_forall fun q => show (0:ℝ) ≤ max q.2 0 from le_max_right _ _⟩
  exact (f.curry.continuous.comp (continuous_projIcc.comp
    ((d.continuous.comp continuous_fst).sub continuous_snd))).continuousAt

omit [CompactSpace I] in
lemma sample_integrable (f : C(Slab T X,ℝ)) (i : I) :
    IntervalIntegrable (sample A hT d f i) volume 0 (c i) :=
  ((b.sample_continuous hT d f).comp (continuous_const.prodMk continuous_id')).intervalIntegrable _ _

end Evolution

end
end PolarHeat.Riemann.Diffusion
