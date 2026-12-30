/-
Uniform control of the differentiated convolution at each intermediate point using only directional differentiability of the endpoint distance.
-/
import PolarHeat.SplitSlope

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

variable {c : ℝ → X} (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
include hc

open Gradient Real
variable {a y : X} {r C R ε B A : ℝ}

set_option maxHeartbeats 600000 in
theorem split_concentration (hb : HasDerivAt (fun u => dist a (c u)^2/2) B 0) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r+s = 1 ∧ ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z,
      |K (r*t) a z * (2*t*k.velocity c (s*t) z + B*K (s*t) z (c 0))| ≤
        ε * (K (r*t) a z * K (s*t) z (c 0) + K t a (c 0)) := by
  obtain ⟨L,H,hH,hL,⟨A,hA,hl⟩,C,_,R,hR,h⟩ := k.gradient_phase hc
  obtain ⟨s,hs,hs₁,h₁,h₂⟩ := choose_length hR hA a (c 0)
  let r := 1-s
  have hr : 0 < r := sub_pos.mpr hs₁
  have e : r+s = 1 := sub_add_cancel _ _
  refine ⟨r,s,hr,hs,e,?_⟩
  intro ε hε
  have he := half_pos hε
  obtain ⟨g,hg,hn⟩ := Gradient.near hr hs e hb hl h₁ he
  have hi : ∀ᶠ t : ℝ in 𝓝 0, 2*t*C ≤ min (ε/2) 1 :=
    ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).eventually
      (ge_mem_nhds (by simpa using lt_min he one_pos : 2*(0:ℝ)*C < min (ε/2) 1))
  have hu := k.split_tail hr hs hg he (by positivity : 0 ≤ |B|+2*H/s)
  have hv := k.split_remainder hr hs h₂ he (C := 1) zero_le_one
  filter_upwards [self_mem_nhdsWithin,(scaled_time hs).eventually h,hu,hv,
    hi.filter_mono nhdsWithin_le_nhds] with t ht h₃ h₄ h₅ h₆ z
  change 0 < t at ht
  have hp := k.nonneg (mul_pos hr ht) a z
  have hq := k.nonneg (mul_pos hs ht) z (c 0)
  refine Gradient.small ht hs hp hq (k.nonneg ht _ _) (exp_pos _).le hε (h₃ z)
    (le_min_iff.mp h₆).1 (le_min_iff.mp h₆).2 (by simpa using h₅ z) ?_
  rcases lt_or_ge (Gradient.cost r s a (c 0) z) g with hz|hz
  · exact Or.inl (hn z hz)
  right
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add le_rfl ?_)) (mul_nonneg hp hq)) (h₄ z hz)
  rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact div_le_div_of_nonneg_right (by linarith [hL z]) hs.le

end HeatKernel
end
end PolarHeat.Riemann
