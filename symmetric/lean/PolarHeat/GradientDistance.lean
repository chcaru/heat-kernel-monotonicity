/-
Sharp pointwise and global bounds with respect to intrinsic distance.
-/
import PolarHeat.GradientNorm
import PolarHeat.IntrinsicExponential
import PolarHeat.PairVelocity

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

theorem Symmetric.slope (s : Symmetric E X) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (x : X) {B : ℝ} (hb : Real.sqrt (energy E f x) < B) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ B * dist y x := by
  obtain ⟨P,hp,h₀,h₁,_,_,_,hs⟩ := s.exponential
  have hd : HasFDerivAt (f ∘ P x) (differential E f x) 0 := by
    have h := (hf.mdifferentiable (by simp) _).comp 0
      ((hp x).mdifferentiable (by simp) 0)
    have he : fderiv ℝ (f ∘ P x) 0 = differential E f x := by
      rw [← mfderiv_eq_fderiv,mfderiv_comp _ (hf.mdifferentiable (by simp) _)
        ((hp x).mdifferentiable (by simp) 0)]
      ext v
      rw [ContinuousLinearMap.comp_apply,h₁,h₀]
      rfl
    rw [← he]
    exact (mdifferentiableAt_iff_differentiableAt.mp h).hasFDerivAt
  rw [energy_norm hf,Real.sqrt_sq (norm_nonneg (differential E f x))] at hb
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (Bridge.radial_slope hd hb)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  obtain ⟨v,hv,he⟩ := hs x y
  rw [Metric.mem_ball,dist_comm] at hy
  have hx := h (y := v) (by rw [dist_zero_right,he]; exact hy)
  simpa only [Function.comp_apply,hv,h₀,sub_zero,he,dist_comm x y] using hx

theorem Symmetric.spatial (s : Symmetric E X) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    {B : ℝ} (hb : ∀ x, Real.sqrt (energy E f x) ≤ B) (x y : X) :
    |f x - f y| ≤ B * dist x y := by
  haveI := s.compact
  suffices h : ∀ x y, f x - f y ≤ B * dist x y by
    exact abs_le'.mpr ⟨h x y,by rw [neg_sub,dist_comm]; exact h y x⟩
  intro a b
  have ht : Tendsto (fun C : ℝ => C * dist a b) (𝓝[>] B) (𝓝 (B * dist a b)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with C hC
  obtain ⟨D,hD,hDC⟩ := exists_between (show B < C from hC)
  let F (z : X) := f z - C * dist z b
  have hc : Continuous F := hf.continuous.sub (continuous_const.mul (continuous_id.dist continuous_const))
  obtain ⟨z,-,hm⟩ := isCompact_univ.exists_isMaxOn ⟨a,Set.mem_univ a⟩ hc.continuousOn
  by_cases hz : z = b
  · have he : f a - C * dist a b ≤ f z - C * dist z b := hm (Set.mem_univ a)
    rw [hz,dist_self] at he
    linarith
  have hd := dist_pos.mpr hz
  obtain ⟨γ,hγ,hz',hb'⟩ := s.metrics.1 z b
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (s.slope hf z ((hb z).trans_lt hD))
  obtain ⟨t,ht,hh'⟩ := exists_between (lt_min one_pos (div_pos hδ hd))
  have h₀ : 0 ∈ Set.Icc (0:ℝ) 1 := by simp
  have h₁ : 1 ∈ Set.Icc (0:ℝ) 1 := by simp
  have hti : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,(lt_min_iff.mp hh').1.le⟩
  have he := hγ t hti 0 h₀
  rw [hz',hb',sub_zero,abs_of_pos ht] at he
  have hseg := hγ.between hti h₁ hti.2
  rw [hz',hb',dist_comm z (γ t)] at hseg
  have hg := (abs_le.mp (hh (y := γ t) (he.trans_lt
    ((lt_div_iff₀ hd).mp (lt_min_iff.mp hh').2)))).1
  have hl := mul_lt_mul_of_pos_right hDC (show 0 < dist (γ t) z by rw [he]; positivity)
  have hi : f (γ t) - C * dist (γ t) b ≤ f z - C * dist z b := hm (Set.mem_univ _)
  linarith [congrArg (fun d => C * d) hseg]
end
end PolarHeat.Riemann
