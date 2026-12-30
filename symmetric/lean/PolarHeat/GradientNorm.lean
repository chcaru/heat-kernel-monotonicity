/-
Identify the coordinate sum of squares with the intrinsic norm of the differential.
-/
import PolarHeat.EnergyTrace
import PolarHeat.LaplacianTrace

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {f : X → ℝ}

attribute [local instance] tangentFinite

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma slope_form (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x v = fderiv ℝ (inChart E f x) (chartAt E x x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x) x v) := by
  let C := chartAt E x
  have hm : inChart E f x ∘ C =ᶠ[𝓝 x] f := by
    filter_upwards [C.open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact congrArg f (C.left_inv hy)
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C x :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds (mem_chart_source E x))
  have hd := mdifferentiableAt_iff_differentiableAt.mpr
    ((twice_smooth hf x).differentiableAt (by norm_num))
  have hh := mfderiv_comp x hd (hc.mdifferentiableAt (by simp))
  rw [hm.mfderiv_eq,mfderiv_eq_fderiv] at hh
  rw [hh]
  rfl

open InnerProductSpace

def differential (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ChartedSpace E X]
    (f : X → ℝ) (x : X) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x

theorem energy_norm (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (x : X) :
    energy E f x = ‖differential E f x‖ ^ 2 := by
  let D : TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)
  have he := b.sum_sq_norm_inner_left ((toDual ℝ _).symm D)
  simp only [toDual_symm_apply,LinearIsometryEquiv.norm_map] at he
  change _ = ‖D‖ ^ 2
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  exact congrArg (fun a : ℝ => a^2) (slope_form hf x (b i)).symm

end
end PolarHeat.Riemann
