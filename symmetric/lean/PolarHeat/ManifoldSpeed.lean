/-
The coordinate metric computes the manifold speed in both directions of each chart.
-/
import PolarHeat.RiemannNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily


omit [FiniteDimensional ℝ E]

lemma lift_speed {x : X} {α : ℝ → E} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (h : α t ∈ (chartAt E x).target) :
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ((chartAt E x).symm ∘ α) t 1‖ ^ 2 =
      chartForm x (α t) (deriv α t) (deriv α t) := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (α t) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds h)
  have ha : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) α t :=
    mdifferentiableAt_iff_differentiableAt.mpr hα
  rw [mfderiv_comp t (hs.mdifferentiableAt (by simp)) ha,mfderiv_eq_fderiv]
  let v := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm (α t) (deriv α t)
  exact (real_inner_self_eq_norm_sq v).symm

lemma chart_speed {x : X} {γ : ℝ → X} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t) (h : γ t ∈ (chartAt E x).source) :
    chartForm x (chartAt E x (γ t)) (deriv (chartAt E x ∘ γ) t) (deriv (chartAt E x ∘ γ) t) =
      ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ ^ 2 := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) (γ t) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds h)
  have ha := mdifferentiableAt_iff_differentiableAt.mp
    ((hs.mdifferentiableAt (by simp)).comp t hγ)
  have he : (chartAt E x).symm ∘ (chartAt E x ∘ γ) =ᶠ[𝓝 t] γ := by
    filter_upwards [hγ.continuousAt.eventually ((chartAt E x).open_source.mem_nhds h)]
      with s hs'
    exact (chartAt E x).left_inv hs'
  have hd := lift_speed ha ((chartAt E x).map_source h)
  rw [he.mfderiv_eq,he.eq_of_nhds] at hd
  exact hd.symm

end
end PolarHeat.Riemann
