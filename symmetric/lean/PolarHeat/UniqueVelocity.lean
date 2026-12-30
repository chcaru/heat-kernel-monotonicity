/-
A geodesic on the symmetric manifold is fixed by its initial point and derivative.
-/
import PolarHeat.GeodesicGerm
import PolarHeat.SegmentExponential
import PolarHeat.IntrinsicJacobi

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {γ : ℝ → X} {d : ℝ}

theorem straight_from (hg : Segment γ) (he : γ 0 = x) :
    ∃ w : TangentSpace 𝓘(ℝ,E) x, ∀ t ∈ Set.Icc (0:ℝ) 1, γ t = R.Exp h x (t • w) := by
  subst x
  obtain ⟨w,-,hw⟩ := R.straight h hg
  exact ⟨w,hw⟩

theorem tangent_germ (hg : Geodesic d γ) (he : γ 0 = x) :
    ∃ w : TangentSpace 𝓘(ℝ,E) x, γ =ᶠ[𝓝[>] 0] fun t => R.Exp h x (t • w) := by
  obtain ⟨r,hr,hg'⟩ := hg.beginning
  obtain ⟨w,hw⟩ := R.straight_from h x hg' (by simpa using he)
  refine ⟨r⁻¹ • w,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hh := hw (t/r) ⟨div_nonneg ht.1.le hr.le,(div_le_one hr).mpr ht.2.le⟩
  rw [div_mul_cancel₀ _ hr.ne',div_eq_mul_inv,mul_smul] at hh
  exact hh

theorem exp_curve_derivative : HasDerivAt (fun t : ℝ => b (R.Exp h x (t • v)))
    (D (E := E) (b := b) x v) 0 := by
  simp_rw [R.Exp_image]
  have hh := (R.pair h x).point_line 0 v
  simp only [zero_add] at hh
  rw [(R.pair h x).d_commuting (by simp [Commute,SemiconjBy])] at hh
  rw [← R.P_action h x v]
  simpa only [SymmetricPair.travel,map_zero,NormedSpace.exp_zero,
    one_apply_eq_self] using! hh
theorem same_velocity (hg : Geodesic ‖v‖ γ) (he : γ 0 = x)
    (hv : HasDerivAt (b ∘ γ) (D (E := E) (b := b) x v) 0) :
    γ 1 = R.Exp h x v := by
  obtain ⟨w,hw⟩ := R.tangent_germ h x hg he
  have heq : v = w := by
    apply h.D_inj x
    refine tendsto_nhds_unique hv.tendsto_slope_zero_right
      ((R.exp_curve_derivative h x w).tendsto_slope_zero_right.congr' ?_)
    filter_upwards [hw] with t ht
    simp only [Function.comp_apply,zero_add,zero_smul,R.Exp_zero,he,ht]
  subst w
  simpa using hg.continue (R.geodesic h x v) R.metric (by simp [he,R.Exp_zero]) hw
end Reflections

end
end PolarHeat.Riemann
