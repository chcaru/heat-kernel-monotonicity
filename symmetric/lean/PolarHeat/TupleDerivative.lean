/-
Differential of the coordinate transition on ordered tangent tuples.
-/
import PolarHeat.HorizontalDerivative

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable {n : ℕ}

variable {q : Args E n}

theorem push_derivative (h : ContDiffAt ℝ 2 ϕ q.1) :
    DifferentiableAt ℝ (push (n := n) ϕ) q ∧
    ∀ d : Args E n, fderiv ℝ (push ϕ) q d =
      (fderiv ℝ ϕ q.1 d.1,fun i =>
        fderiv ℝ ϕ q.1 (d.2 i) + fderiv ℝ (fderiv ℝ ϕ) q.1 d.1 (q.2 i)) := by
  have hf := (h.differentiableAt (by decide)).hasFDerivAt.comp q (hasFDerivAt_fst ..)
  have hg := ((h.fderiv_right (m := 1) (by decide)).differentiableAt
    one_ne_zero).hasFDerivAt.comp q (hasFDerivAt_fst ..)
  have hv (i : Fin n) := hg.clm_apply
    ((hasFDerivAt_apply (𝕜 := ℝ) i q.2).comp q (hasFDerivAt_snd ..))
  let H := fun i : Fin n => fun z : Args E n => fderiv ℝ ϕ z.1 (z.2 i)
  have hd (i : Fin n) : DifferentiableAt ℝ (H i) q := (hv i).differentiableAt
  have hu := hf.prodMk (hasFDerivAt_pi.mpr fun i => (hd i).hasFDerivAt)
  refine ⟨hu.differentiableAt,fun d => ?_⟩
  refine (congrArg (fun L : Args E n →L[ℝ] Args F n => L d) hu.fderiv).trans ?_
  refine Prod.ext rfl (funext fun i => ?_)
  change fderiv ℝ (H i) q d = _
  rw [show fderiv ℝ (H i) q = _ from (hv i).fderiv]
  rfl

end Tensor
end
end PolarHeat.Geometry
