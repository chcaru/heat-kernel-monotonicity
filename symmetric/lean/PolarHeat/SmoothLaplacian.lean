/-
Linearity of the intrinsic Laplacian on smooth functions.
-/
import PolarHeat.LaplacianLinear

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f g : X → ℝ}

theorem twice_smooth [IsManifold 𝓘(ℝ,E) ∞ X] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    Twice E f := by
  intro x
  have hy := (chartAt E x).map_source (mem_chart_source E x)
  have h : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (chartAt E x x) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hy)
  exact (contMDiffAt_iff_contDiffAt.mp ((hf _).comp _ h)).of_le (by decide)

lemma second_scalar {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (c : ℝ) (a b : E) :
    second (c • u) x a b = c * second u x a b := by
  have he : fderiv ℝ (c • u) =ᶠ[𝓝 x] c • fderiv ℝ u := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact fderiv_const_smul (hy.differentiableAt (by norm_num)) _
  rw [second,he.fderiv_eq,fderiv_const_smul
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem laplacian_add (hf : Twice E f) (hg : Twice E g) (x : X) :
    laplacian E (fun y => f y + g y) x = laplacian E f x + laplacian E g x := by
  have hh : Twice E (fun y => f y + g y) := fun y => (hf y).add (hg y)
  have hv := laplacian_sub hh hg x
  simp only [add_sub_cancel_right] at hv
  exact (eq_sub_iff_add_eq.mp hv).symm

theorem laplacian_smul (hf : Twice E f) (c : ℝ) (x : X) :
    laplacian E (fun y => c * f y) x = c * laplacian E f x := by
  simp only [laplacian,show inChart E (fun y => c * f y) x = c • inChart E f x from rfl,
    second_scalar (hf x),fderiv_const_smul ((hf x).differentiableAt (by norm_num)),
    smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
end
end PolarHeat.Riemann
