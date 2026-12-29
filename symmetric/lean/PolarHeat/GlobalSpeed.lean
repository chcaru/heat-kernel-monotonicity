/-
Recover the spectral speed bound on every orbit by dyadic subdivision and density.
-/
import PolarHeat.LocalSpeed
import PolarHeat.TranslationAction

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame

namespace RadialMetric
variable (D : RadialMetric R T)

lemma extend_speed {y : X} {c : ℝ}
    (h : ∀ᶠ v in 𝓝 (0:V),dist (T.shift v y) y ≤ c*‖v‖) (v : V) :
    dist (T.shift v y) y ≤ c*‖v‖ := by
  have ht : Tendsto (fun n : ℕ => ((1/2:ℝ)^n) • v) atTop (𝓝 0) := by
    simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).smul_const v
  obtain ⟨n,hn⟩ := (ht.eventually h).exists
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    let u := ((1/2:ℝ)^n.succ) • v
    have he : ((1/2:ℝ)^n) • v = u+u := by unfold u;rw [pow_succ',mul_smul];module
    rw [he,← T.twice,IsometryEquiv.mul_apply,← two_smul ℝ,norm_smul,
      Real.norm_of_nonneg two_pos.le]
    have hq := dist_triangle (T.shift u (T.shift u y)) (T.shift u y) y
    rw [(T.shift u).dist_eq] at hq
    change dist (T.shift u y) y ≤ c*‖u‖ at hn
    linarith

include D in
theorem speed (y : X) (v : V) : dist (T.shift v y) y ≤ ‖v‖ := by
  obtain ⟨e,x,he,hx⟩ := D.represent (T.rev 0 y)
  let f := fun t : ℝ => T.rev 0 (e (T.chart (t • x)))
  have hc : Continuous f :=
    (T.rev 0).continuous.comp (e.continuous.comp (T.continuous.comp
      (continuous_id.smul continuous_const)))
  have hu : f 1 = y := by
    unfold f
    rw [one_smul,hx,← IsometryEquiv.mul_apply,T.rev_rev]
    rfl
  have ht : Tendsto f (𝓝[≠] (1:ℝ)) (𝓝 y) := hu ▸
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ((T.shift v).continuous.continuousAt.tendsto.comp ht |>.dist ht)
  filter_upwards [regular_ray R x] with t h
  show dist (T.shift v (f t)) (f t) ≤ ‖v‖
  have hj : Tendsto (fun ε : ℝ => (1+ε)*‖v‖) (𝓝[>] 0) (𝓝 ‖v‖) := by
    simpa using! ((show Continuous fun ε : ℝ => (1+ε)*‖v‖ by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto hj ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact extend_speed (D.local_speed e he h rfl hε) v

def action (D : RadialMetric R T) : Translation X V where
  move x := T.shift x
  origin y := by rw [T.identity];rfl
  speed := D.speed

lemma is_action [CompactSpace X] : D.action.Action := by
  intro x y a
  change T.shift (x+y) a = _
  rw [T.add];rfl

lemma at_pole (x : V) : D.action.move x T.pole = T.chart x := by
  change T.shift x _ = _
  rw [← M.center _ _ T.mem,T.on_flat,add_zero]

end RadialMetric
end
end PolarHeat
