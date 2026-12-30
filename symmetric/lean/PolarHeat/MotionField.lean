/-
Smooth infinitesimal action in exponential coordinates, using the local inverse.
-/
import PolarHeat.ParameterMotion
import PolarHeat.WindowPush

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

variable (e : Motion E φ)

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem Window.inverse (w : Window E φ g U) (ha : a ∈ U) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ (Function.invFunOn φ U) (φ a) := by
  obtain ⟨ψ,hψ⟩ := (w.regular ha).local_inverse w.smooth
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E (φ a)) (φ a) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E _).open_source.mem_nhds (mem_chart_source _ _))
  apply ((contMDiffAt_iff_contDiffAt.mpr hψ.regular.self_of_nhds).comp (φ a) hh).congr_of_eventuallyEq
  unfold Filter.EventuallyEq
  rw [← open_of_surjective (w.smooth a) ((w.regular ha).onto w.smooth),
    eventually_map]
  filter_upwards [w.domain.mem_nhds ha,hψ.left] with y hy hl
  exact (w.one.leftInvOn_invFunOn hy).trans hl.symm

namespace Motion

def lift (U : Set T) (r : ℝ) (a : T) : T := Function.invFunOn φ U (e.e r (φ a))

def field (U : Set T) (a : T) : T := deriv (fun r => e.lift U r a) 0

variable (w : Window E φ g U)
include w

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem lift_smooth (ha : a ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry (e.lift U)) (0,a) := by
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ (Function.invFunOn φ U) (e.e 0 (φ a)) := by
    rw [e.zero];exact w.inverse ha
  exact contMDiffAt_iff_contDiffAt.mp (hc.comp (0,a) (e.smooth _))

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem field_smooth (ha : a ∈ U) : ContDiffAt ℝ ∞ (e.field U) a := by
  have he : e.field U =ᶠ[𝓝 a] fun z => fderiv ℝ (Function.uncurry (e.lift U)) (0,z) (1,0) := by
    filter_upwards [w.domain.mem_nhds ha] with z hz
    have hh := (e.lift_smooth w hz).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 z))).deriv
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact (((e.lift_smooth w ha).fderiv_right (m := ∞) (by simp)).comp a
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const

end Motion
end
end PolarHeat.Riemann
