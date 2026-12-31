/-
The time integral is a bounded linear function of the entire source slab.
-/
import PolarHeat.SlabIntegral

open Filter MeasureTheory
open scoped Topology ContDiff

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X I : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace I] [CompactSpace I]
    {D : Submodule ℝ C(X,ℝ)} {G : D →ₗ[ℝ] C(X,ℝ)} {l : StrongDual ℝ C(X,ℝ)}
    {A : ℝ → StrongDual ℝ C(X,ℝ)} {T : ℝ}

namespace Evolution
variable (b : Evolution G l A) (hT : 0 ≤ T) (c d : C(I,ℝ))

def response (b : Evolution G l A) (hT : 0 ≤ T) (c d : C(I,ℝ)) :
    C(Slab T X,ℝ) →ₗ[ℝ] C(I,ℝ) where
  toFun f := ⟨fun i => ∫ s in (0:ℝ)..c i, sample A hT d f i s,
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (b.sample_continuous hT d f) c.continuous⟩
  map_add' f g := by
    ext i
    have hs : sample A hT d (f+g) i = fun s => sample A hT d f i s + sample A hT d g i s := by
      funext s
      unfold sample
      rw [← map_add]
      rfl
    exact (congrArg (fun k : ℝ → ℝ => ∫ s in (0:ℝ)..c i, k s) hs).trans
      (intervalIntegral.integral_add (b.sample_integrable hT c d f i)
        (b.sample_integrable hT c d g i))
  map_smul' t f := by
    ext i
    have hs : sample A hT d (t • f) i = fun s => t • sample A hT d f i s := by
      funext s
      unfold sample
      rw [← map_smul]
      rfl
    exact (congrArg (fun k : ℝ → ℝ => ∫ s in (0:ℝ)..c i, k s) hs).trans
      (intervalIntegral.integral_smul _ _)

include b
lemma bounded (f : C(Slab T X,ℝ)) :
    ‖b.response hT c d f‖ ≤ (‖l‖ * ‖c‖) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  have hx (u : Set.Icc (0:ℝ) T) : ‖f.curry u‖ ≤ ‖f‖ :=
    ((f.curry u).norm_le (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm (u,x)
  have hs (s : ℝ) : ‖sample A hT d f i s‖ ≤ ‖l‖ * ‖f‖ :=
    ((A (max s 0)).le_opNorm _).trans (mul_le_mul (b.bound _) (hx _) (norm_nonneg _) (norm_nonneg l))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=c i) (fun s _ => hs s)).trans ?_
  rw [sub_zero,← Real.norm_eq_abs,mul_right_comm]
  gcongr
  exact c.norm_coe_le_norm _

end Evolution

end
end PolarHeat.Riemann.Diffusion
