/-
Derive the arbitrary-source hypotheses for differentiating across a midpoint from the heat resolution and scalar bound.
-/
import PolarHeat.SourceJoint
import PolarHeat.RegularAnalysis
import PolarHeat.SheetEstimates

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]
    {a : X} {D B r t : ℝ}

open Bridge

attribute [local instance] LaplaceData.normed LaplaceData.hilbert LaplaceData.finite
attribute [local instance] SpectralSpace.normed SpectralSpace.hilbert SpectralSpace.finite

theorem LaplaceData.path_estimates (p : LaplaceData μ K) (d : RadialMetric R T) (x v w : V) :
    Bridge.Semigroup μ K (pathIn T.chart x v w) ∧ Upper K (pathIn T.chart x v w) := by
  obtain ⟨_,_,_,_,hu⟩ := p.estimates
  let P := p.spectrum d
  have hm : p.resolution.Motion T.pole T.chart := by
    have h := P.geometry.motion P.symmetry P.pole
    have e : (fun y => P.translation.move y P.pole) = T.chart := funext d.at_pole
    rw [e] at h
    exact h
  obtain ⟨J,S,h⟩ := p.resolution.sources hm
  have hb (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, (S z).envelope t ≤ exp (ε/(4*t)) := by
    filter_upwards [hu.upper _ (half_pos hε),self_mem_nhdsWithin,
      three_absorb (show -ε < -(ε/2) by linarith)] with t ht hp h₁ z
    have H (y : X) : K t y y ≤ exp (ε/2/(4*t)) := by
      simpa only [dist_self,zero_pow (by decide : 2 ≠ 0),sub_zero] using
        (le_abs_self _).trans (ht y y)
    rw [neg_neg,neg_neg] at h₁
    exact (h t hp z).2.trans (by linarith [H z,H T.pole,exp_pos (ε/2/(4*t))])
  have h₀ (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z y,
      |(S z).profile t y| ≤ exp ((ε-dist z (T.chart y)^2)/(4*t)) := by
    filter_upwards [hu.upper _ hε,self_mem_nhdsWithin] with t ht hp z y
    rw [(h _ hp z).1]
    exact ht _ _
  have hd (t) (ht : 0 < t) (z : X) (s : ℝ) :
      HasDerivAt (fun r => K t z (pathIn T.chart x v w r))
        (((S z).step (0,v)).profile t (x-w+s • v)) s := by
    simpa only [(h _ ht z).1,pathIn,sub_add_eq_add_sub] using
      (S z).along v t ht (x-w) s
  refine ⟨⟨p.kernel.pos,?_,?_,fun t ht z s => (hd t ht z s).differentiableAt,?_,?_⟩,
    hu.upper,?_⟩
  · intro t ht z
    exact (p.kernel.joint t ht).comp (continuous_const.prodMk continuous_id)
  · intro t ht y
    exact (p.kernel.joint t ht).comp (continuous_id.prodMk continuous_const)
  · intro t ht
    simp only [fun z s => (hd t ht z s).deriv]
    exact Spectrum.source_joint S T.continuous h p.kernel.joint (x-w) v ht
  · intro t ht a y
    simpa only [add_halves] using p.kernel.law _ (half_pos ht) _ (half_pos ht) a y
  intro ε hε
  filter_upwards [Spectrum.source_decay S T.continuous hb h₀ (x-w) [v] ε hε,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with t hh ht ht' z
  change 0 < t at ht
  change t < 1/4 at ht'
  rw [velocity,(hd t ht z 0).deriv,abs_mul,abs_of_pos (by positivity : 0 < 4*t)]
  simp only [pathIn,zero_smul,add_zero]
  exact (mul_le_of_le_one_left (abs_nonneg _) (show 4*t ≤ 1 by linarith)).trans (hh z)
end
end PolarHeat
