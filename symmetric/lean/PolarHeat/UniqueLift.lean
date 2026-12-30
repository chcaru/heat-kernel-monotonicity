/-
Any minimizing exponential ray that extends beyond the endpoint is its sole shortest lift.
-/
import PolarHeat.ShortestLift
import PolarHeat.ProlongedSegment
import PolarHeat.ExponentialTrial
import PolarHeat.RadialMinimization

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

open Geometry Metric

theorem prolong {r : ℝ} (hr : 1 < r) (hd : dist x (R.Exp h x (r • v)) = ‖r • v‖) :
    dist x (R.Exp h x v) = ‖v‖ ∧
    dist (R.Exp h x (r • v)) (R.Exp h x v) = (r-1)*‖v‖ ∧
    dist (R.Exp h x (r • v)) x = dist (R.Exp h x (r • v)) (R.Exp h x v) +
      dist x (R.Exp h x v) := by
  have hp := zero_lt_one.trans hr
  have hs := (R.minimizes h x _).mpr hd
  have hi : r⁻¹ ∈ Set.Icc (0:ℝ) 1 := ⟨(inv_pos.mpr hp).le,(inv_lt_one_of_one_lt₀ hr).le⟩
  have he := hs.between hi (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) hi.2
  have hy := LocalFlats.advance hs (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) hi hi.1
  simp only [zero_smul,R.Exp_zero,one_smul,inv_smul_smul₀ hp.ne',hd,sub_zero,norm_smul,
    Real.norm_of_nonneg hp.le,inv_mul_cancel_left₀ hp.ne'] at he hy
  refine ⟨hy,?_,?_⟩
  · rw [dist_comm]
    linarith
  rw [dist_comm _ x,hd,norm_smul,Real.norm_of_nonneg hp.le,dist_comm _ (R.Exp h x v)]
  linarith

theorem sole_of_beyond {r : ℝ} (hr : 1 < r) (hd : dist x (R.Exp h x (r • v)) = ‖r • v‖) :
    Sole (R.Exp h x) v := by
  by_cases hv : v = 0
  · rw [hv]
    exact Sole.zero _
  obtain ⟨h₁,h₂,h₃⟩ := R.prolong h x v hr hd
  have hp := mul_pos (sub_pos.mpr hr) (norm_pos_iff.mpr hv)
  intro w hw hn
  have hd' : dist x (R.Exp h x w) = ‖w‖ :=
    (R.length_bound h x w).antisymm (by rwa [hw,h₁])
  have he := R.metric.unique_arc R.joined ((R.minimizes h x v).mpr h₁)
    ((R.minimizes h x w).mpr hd') (z := R.Exp h x (r • v)) (by simp) (by simp [hw])
    (by simpa [h₂] using hp) (by simpa [R.Exp_zero] using h₃)
  obtain ⟨g,U,H⟩ := R.window h x
  have hi (u : TangentSpace 𝓘(ℝ,E) x) : ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ U :=
    (((continuous_id.smul continuous_const : Continuous fun t : ℝ => t • u).tendsto
      0).mono_left nhdsWithin_le_nhds).eventually (H.domain.mem_nhds (by simp [H.origin]))
  obtain ⟨t,ht,ha,hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).and ((hi w).and (hi v))).exists
  exact smul_right_injective _ ht.1.ne' (H.one ha hb (he (show t ∈ Set.Icc (0:ℝ) 1
    from ⟨ht.1.le,ht.2⟩)).symm)
end Reflections

end
end PolarHeat.Riemann
