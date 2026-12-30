/-
Uniform length gap away from the sole minimizing segment, including the constant segment.
-/
import PolarHeat.SegmentImage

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

namespace Window

variable (w : Window E φ g U)

open Reflections Real

variable {j b l : ℕ} {s ρ : ℝ}
include w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma detour (c : Truncation χ) (hs : tsupport χ ⊆ U)
    (ha : raySet a ⊆ U) (hc : ∀ z ∈ raySet a, χ =ᶠ[𝓝 z] fun _ => 1)
    (hu : Unbroken φ a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ tsupport χ, ¬(χ =ᶠ[𝓝 y] fun _ => 1) →
      ‖a‖ + 6*ρ ≤ ‖y‖ + dist (φ a) (φ y) := by
  let C := tsupport χ ∩ (interior {y | χ y = 1})ᶜ
  have hC : IsCompact C := c.compact.inter_right isOpen_interior.isClosed_compl
  have hm (z) (hz : z ∈ C) : ¬(χ =ᶠ[𝓝 z] fun _ => 1) :=
    fun h => hz.2 (mem_interior_iff_mem_nhds.mpr h)
  rcases C.eq_empty_or_nonempty with he|he
  · refine ⟨1,one_pos,?_⟩
    intro y hy h
    have hy' : y ∈ C := ⟨hy,fun hi => h (mem_interior_iff_mem_nhds.mp hi)⟩
    simp [he] at hy'
  let D (y : T) := ‖y‖ + dist (φ a) (φ y)
  obtain ⟨z,hz,hl⟩ := hC.exists_isMinOn he
    (show Continuous D from continuous_norm.add (continuous_const.dist w.smooth.continuous)).continuousOn
  have hi : ‖a‖ < D z := by
    have he : dist (φ 0) (φ z) = ‖z‖ := (dist_comm _ _).trans (w.distance _ (hs hz.1))
    have hh : dist (φ 0) (φ a) = ‖a‖ := (dist_comm _ _).trans (w.distance _ (ha (ray_mem _)))
    by_contra! h
    obtain ⟨v,hv,hv'⟩ := hu (φ z) (by
      unfold D at h
      linarith [dist_triangle (φ 0) (φ z) (φ a),dist_comm (φ z) (φ a)])
    have eq := w.one (ha hv) (hs hz.1) hv'
    exact hm z hz (eq ▸ hc _ hv)
  refine ⟨(D z - ‖a‖)/6,by linarith,?_⟩
  intro y hy hn
  have hl' : D z ≤ D y := hl (show y ∈ C from
    ⟨hy,fun h => hn (mem_interior_iff_mem_nhds.mp h)⟩)
  exact (show ‖a‖ + 6*((D z - ‖a‖)/6) ≤ D z by linarith).trans hl'
end Window
end
end PolarHeat.Riemann
