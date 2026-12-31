/-
A complete solution of the geodesic equation minimizes Riemannian length precisely when distances on its unit interval are proportional to the parameter.
-/
import PolarHeat.SpeedMinimizer

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

def Shortest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (γ : ℝ → X) : Prop :=
  GeodesicEquation E γ ∧ pathELength 𝓘(ℝ,E) γ 0 1 = edist (γ 0) (γ 1)

lemma speed_eq (h : Geodesic d γ) (g : Segment γ) : d = dist (γ 0) (γ 1) := by
  obtain ⟨r,hr,hh⟩ := h 0
  obtain ⟨t,ht,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hr))).exists
  have he := hh _ (mem_ball_self hr) _ hu
  rw [g 0 (by simp) t (Set.Ioo_subset_Icc_self ht)] at he
  exact mul_left_cancel₀ (by simpa using ht.1.ne') he.symm

theorem shortest : Shortest E γ ↔ Geodesic (dist (γ 0) (γ 1)) γ ∧ Segment γ := by
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨d,hd⟩ := geodesic_iff.mp h
    have hc := (smooth (E:=E) hd).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have hg := speed_segment hc.contMDiffOn (fun t _ => velocity hd t) he
    exact ⟨speed_eq hd hg ▸ hd,hg⟩
  rintro ⟨h,_⟩
  refine ⟨geodesic_iff.mpr ⟨_,h⟩,?_⟩
  rw [length_of_speed zero_le_one (fun t _ => velocity h t),sub_zero,one_mul,edist_dist]

end Affine

end
end PolarHeat.Riemann
