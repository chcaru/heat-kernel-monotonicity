/-
The normalization and off-pole limits for the comparison principle follow from the same metric estimates as the Gaussian walk.
-/
import PolarHeat.OffPoleSlope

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


omit [InnerProductSpace ℝ V] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V] in
lemma diagonal_limit (T : Transvection M) (k : Walk.Kernel μ K)
    (h : Walk.Estimates K a D B r) :
    ∃ S : ℝ → ℝ → ℝ, (∀ t, 0 < t → ∀ r, 0 < S t r) ∧
      Tendsto (fun p : ℝ × V => S p.1 ‖p.2‖ * onFlat T K p.1 p.2)
        ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 0) (𝓝 1) := by
  let S := fun (s d : ℝ) => exp (-(log (K s a a)) + d^2/(4*s))
  refine ⟨S,fun _ _ _ => exp_pos _,?_⟩
  let F := fun z : ℝ × V => Walk.remainder K a z.1 T.pole (T.chart z.2)
  have near : ∀ᶠ x : V in 𝓝 0, dist T.pole (T.chart x) = ‖x‖ ∧ ‖x‖ ≤ r := by
    filter_upwards [Metric.ball_mem_nhds (0:V) (lt_min M.positive h.radius)] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    refine ⟨?_,(lt_min_iff.mp hx).2.le⟩
    have he := M.small _ _ T.mem 0 x (by simpa using (lt_min_iff.mp hx).1)
    simpa [M.center _ _ T.mem] using he
  have hb : Tendsto (fun z : ℝ × V => B*‖z.2‖^2)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 (0:V)) (𝓝 0) := by
    simpa using! (((tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := 𝓝 (0:V))).norm.pow 2).const_mul B)
  have hf : Tendsto F ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [tendsto_fst.eventually h.correction,tendsto_snd.eventually near] with z hz he
    simpa only [F,Walk.remainder,he.1] using hz _ _ (he.1.trans_le he.2)
  have hu := hf.rexp
  rw [exp_zero] at hu
  refine hu.congr' ?_
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin,tendsto_snd.eventually near] with z hz he
  change 0 < z.1 at hz
  simp only [F,S,onFlat,Walk.remainder,he.1,sub_eq_add_neg,add_assoc,exp_add,
    exp_log (k.pos _ hz _ _)]
  ring

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V] in
theorem pole_germ (T : Transvection M) (k : Walk.Kernel μ K) (h : Walk.Estimates K a D B r) :
    PoleGerm L (onFlat T K) := by
  refine ⟨diagonal_limit T k h,?_⟩
  intro x hx hn
  have hd : 0 < dist T.pole (T.chart x) := by
    rw [(M.cell T.mem).mp hx];exact norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,he⟩ := exists_between hd
  have hh : ∀ᶠ y in 𝓝 x, δ ≤ dist T.pole (T.chart y) :=
    (continuous_const.dist T.continuous).continuousAt (le_mem_nhds he)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_fst.eventually (h.tail _ hδ _ (half_pos hε)),tendsto_snd.eventually hh,
    tendsto_fst.eventually self_mem_nhdsWithin] with z hz hy ht
  rw [Function.uncurry,onFlat,dist_zero_right,Real.norm_of_nonneg (k.pos _ ht T.pole (T.chart z.2)).le]
  exact (hz _ _ hy).trans_lt (half_lt_self hε)
end
end PolarHeat
