/-
The line-segment integral of the differential. Smooth dependence includes auxiliary parameters.
-/
import ClassicalGroups.ParameterSmooth
import ClassicalGroups.ConvexGluing

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]


variable {f : V → W}

def chord (f : V → W) (x y : V) : V →L[ℝ] W :=
  ∫ u in (0:ℝ)..1, fderiv ℝ f (x + u • y)

omit [FiniteDimensional ℝ V] in
theorem chord_zero (f : V → W) (x : V) : chord f x 0 = fderiv ℝ f x := by
  letI := FiniteDimensional.complete ℝ W
  simp [chord]

omit [FiniteDimensional ℝ V] in
theorem chord_eval (hf : ContDiff ℝ ∞ f) (x y : V) :
    chord f x y y = f (x + y) - f x := by
  letI := FiniteDimensional.complete ℝ W
  let a := fun u : ℝ => x + u • y
  have hc : Continuous (fun u => fderiv ℝ f (a u)) :=
    (hf.fderiv_right (m := ∞) (by simp)).continuous.comp (by unfold a; fun_prop)
  have h (u : ℝ) : HasDerivAt (f ∘ a) (fderiv ℝ f (a u) y) u := by
    apply (hf.differentiable (by simp) (a u)).hasFDerivAt.comp_hasDerivAt
    simpa [a] using ((hasDerivAt_id' u).smul_const y).const_add x
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
    ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  unfold chord
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  simpa [a] using he

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem partial_smooth {g : E → V → W} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun z : E × V => fderiv ℝ (g z.1) z.2) := by
  let P := ContinuousLinearMap.inr ℝ E V
  have h (x : E) (y : V) : HasFDerivAt (fun z => (x,z)) P y := by
    simpa [P,ContinuousLinearMap.inr] using (hasFDerivAt_const x y (𝕜 := ℝ)).prodMk (hasFDerivAt_id y)
  have he (z : E × V) : fderiv ℝ (g z.1) z.2 = (fderiv ℝ (Function.uncurry g) z).comp P := by
    have hh := ((hg.differentiable (by simp) z).hasFDerivAt.comp z.2 (h z.1 z.2)).fderiv
    exact hh
  simp_rw [he]
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem chord_smooth {g : E → V → W} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    {x y : E → V} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun z => chord (g z) (x z) (y z)) := by
  apply FirstFoot.Branches.integral_smooth (f := fun p : E × ℝ =>
    fderiv ℝ (g p.1) (x p.1 + p.2 • y p.1))
  exact (partial_smooth hg).comp
    (contDiff_fst.prodMk ((hx.comp contDiff_fst).add (contDiff_snd.smul (hy.comp contDiff_fst))))
end
end HeatKernel.ClassicalGroups.Matching
