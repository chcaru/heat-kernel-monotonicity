/-
Every constant-speed C¹ curve realizing the Riemannian distance realizes it on all subintervals with the same speed.
-/
import PolarHeat.ConstantSpeedLength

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

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

variable {a b : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem speed_segment (h : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ I)
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ = d)
    (hm : pathELength 𝓘(ℝ,E) γ 0 1 = edist (γ 0) (γ 1)) : Segment γ := by
  have h₀ : 0 ≤ d := (hd (1/2) (by constructor <;> norm_num)) ▸ norm_nonneg _
  have he : dist (γ 0) (γ 1) = d := by
    rw [length_of_speed zero_le_one hd,sub_zero,one_mul,edist_dist] at hm
    exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg h₀).mp hm.symm
  have hle (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      dist (γ a) (γ b) ≤ (b-a)*d := by
    have hc := riemannianEDist_le_pathELength (h.mono (Set.Icc_subset_Icc ha hb)) rfl rfl hab
    rw [← IsRiemannianManifold.out,edist_dist,
      length_of_speed hab (fun t ht => hd t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)] at hc
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hab) h₀)).mp hc
  have hh (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      dist (γ a) (γ b) = |a-b| * dist (γ 0) (γ 1) := by
    rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab)]
    refine le_antisymm (hle a b ha.1 hb.2 hab) ?_
    linarith [hle 0 a le_rfl ha.2 ha.1,hle b 1 hb.1 le_rfl hb.2,
      dist_triangle (γ 0) (γ a) (γ 1),dist_triangle (γ a) (γ b) (γ 1)]
  intro a ha b hb
  rcases le_total a b with u|u
  · exact hh a b ha hb u
  rw [dist_comm,abs_sub_comm]
  exact hh b a hb ha u

end Affine

end
end PolarHeat.Riemann
