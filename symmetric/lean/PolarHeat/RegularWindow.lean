/-
Local construction of a regular injective metric region at the origin.
-/
import PolarHeat.MetricWindow
import PolarHeat.NormalizeMetric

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

namespace Parameters

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

include s

omit [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Regular.positive_near (hi : Regular E φ a) :
    ∀ᶠ y in 𝓝 a, Positive (induced E φ y) := by
  obtain ⟨ψ,hψ⟩ := hi.local_inverse s
  obtain ⟨A,hA⟩ := hi
  have hd := hψ.smooth.self_of_nhds.differentiableAt (by simp)
  have hh : HasFDerivAt (localMap E φ (φ a)) (A : T →L[ℝ] E) a := hA.symm ▸ hd.hasFDerivAt
  filter_upwards [nearby_invertible hψ.smooth hh,
    (s a).continuousAt.eventually ((chartAt E _).open_source.mem_nhds
      (mem_chart_source E (φ a)))] with y hy hz
  obtain ⟨B,hB⟩ := hy
  have hp := positive_chart ((chartAt E (φ a)).map_source hz)
  have he := induced_local s hz
  refine ⟨fun u v => ?_,fun v hv => ?_⟩
  · rw [← he,← he]
    exact hp.symm _ _
  rw [← he,hB.fderiv]
  exact hp.pos _ ((map_ne_zero_iff B B.injective).mpr hv)

theorem around (hd : Module.finrank ℝ T = Module.finrank ℝ E)
    (ho : induced E φ 0 = innerSL ℝ)
    (hg : ∀ v, induced E φ v v = innerSL ℝ v)
    (hr : ∀ᶠ v in 𝓝 (0:T), dist (φ v) (φ 0) = ‖v‖) :
    ∃ (g : T → Form T) (U : Set T), Window E φ g U := by
  have hp : Positive (induced E φ 0) := by
    rw [ho]
    exact ⟨fun u v => real_inner_comm v u,fun _ hv => real_inner_self_pos.mpr hv⟩
  have hi := regular_of_positive s hd hp
  obtain ⟨ψ,hψ⟩ := hi.local_inverse s
  obtain ⟨g,hg',he⟩ := Geometry.normalize (induced_smooth s) ho (hi.positive_near s)
  obtain ⟨U,hU,hu,h0⟩ := _root_.mem_nhds_iff.mp (he.and (hr.and hψ.left))
  refine ⟨g,U,hu,h0,s,?_,hd,hg',fun _ hv => (hU hv).1,?_,fun _ hv => (hU hv).2.1⟩
  · intro a ha b hb hab
    have h₁ := (hU ha).2.2
    have h₂ := (hU hb).2.2
    exact h₁.symm.trans ((congrArg (ψ ∘ chartAt E (φ 0)) hab).trans h₂)
  intro a ha
  exact (DFunLike.congr_fun (hU ha).1 a).trans (hg a)
end Parameters
end
end PolarHeat.Riemann
