/-
Metric speed, weak pointwise gradient bounds and the Dirichlet integral on an eigenspace.
-/
import PolarHeat.Resolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {ev : X → E} {r : ℝ}

def component (ev : X → E) (a : E) (x : X) := inner ℂ (ev x) a

def Integrated {X : Type*} [MeasurableSpace X] (f : X → ℝ) (r : ℝ) (μ : Measure X) :=
  Integrable f μ ∧ ∫ y, f y ∂μ = r

/-- The two integral identities follow from an orthonormal eigenbasis and the
Dirichlet form. A bound by the full gradient norm suffices, even for complex functions. -/
structure Dirichlet (μ : Measure X) (ev : X → E) (r : ℝ) : Prop where
  norm : ∀ a, Integrated (fun y => ‖component ev a y‖ ^ 2) (‖a‖ ^ 2) μ
  energy : ∀ a, ∃ g : X → ℝ, (∀ y, 0 ≤ g y) ∧
    (∀ y, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 y,
      ‖component ev a z - component ev a y‖ ≤ (g y + ε) * dist z y) ∧
    Integrated (fun y => g y ^ 2) (r * ‖a‖ ^ 2) μ

structure Translation (X V : Type*) [MetricSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  move : V → X → X
  origin : ∀ y, move 0 y = y
  speed : ∀ y v, dist (move v y) y ≤ ‖v‖

omit [MeasurableSpace X] in
lemma Translation.along (A : Translation X V) (y : X) (v : V) :
    Tendsto (fun t : ℝ => A.move (t • v) y) (𝓝[>] 0) (𝓝 y) := by
  have hl : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((continuous_id.smul continuous_const : Continuous
      (fun t : ℝ => t • v)).norm.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => A.speed _ _) hl)

omit [MeasurableSpace X] in
lemma Translation.bound (A : Translation X V) {f : X → ℂ} {g : ℝ} (hg : 0 ≤ g) (y : X) (v : V)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 y, ‖f z - f y‖ ≤ (g+ε) * dist z y)
    {d : ℂ} (hd : HasDerivAt (fun t : ℝ => f (A.move (t • v) y)) d 0) :
    ‖d‖ ≤ g * ‖v‖ := by
  have he (ε : ℝ) (hε : 0 < ε) : ‖d‖ ≤ (g+ε) * ‖v‖ := by
    refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
    filter_upwards [(A.along y v).eventually (hf ε hε),self_mem_nhdsWithin] with t ht hp
    have hp' : 0 < t := hp
    rw [zero_add,zero_smul,A.origin,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp').le]
    apply le_trans (mul_le_mul_of_nonneg_left (ht.trans
      (mul_le_mul_of_nonneg_left (A.speed _ _) (by positivity))) (inv_pos.mpr hp').le)
    rw [norm_smul,Real.norm_of_nonneg hp'.le]
    field_simp
    exact le_rfl
  have hl : Tendsto (fun ε : ℝ => (g+ε)*‖v‖) (𝓝[>] 0) (𝓝 (g * ‖v‖)) := by
    simpa using! ((continuous_const.add continuous_id : Continuous
      (fun t : ℝ => g+t)).mul continuous_const |>.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun t ht => he _ ht)
end
end PolarHeat
