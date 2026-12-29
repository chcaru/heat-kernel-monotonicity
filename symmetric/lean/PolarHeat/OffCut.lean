/-
The local C² off-cut heat asymptotic is an explicit input here.
The Gaussian differentiation and all ensuing first and mixed limits
are conclusions. Physical time has generator Δ.
-/
import PolarHeat.BellRules
import PolarHeat.JacobiField

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {K : ℝ → V → ℝ}
    {S : ℝ → ℝ} {x v c z : V}

/-- S is the normalization at x, with the common dimension factor
and the value of the inverse Gaussian there. -/
structure OffCut (R : ι → Factor V) (S : ℝ → ℝ) (K : ℝ → V → ℝ) (c x : V) : Prop where
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (K t)
  value : Tendsto (fun t => S t * K t x) (𝓝[>] 0) (𝓝 (amp R (x-c)))
  slope : ∀ v, Tendsto (fun t =>
    S t * fderiv ℝ (unweight (2*t) c x (K t)) x v) (𝓝[>] 0)
      (𝓝 (amp R (x-c) * ampSlope R (x-c) v))
  second_order : ∀ v w, ∃ a, Tendsto (fun t =>
    S t * second (unweight (2*t) c x (K t)) x v w) (𝓝[>] 0) (𝓝 a)

lemma time_two : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝 0) := by
  simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
    ((continuous_const.mul continuous_id : Continuous (fun t : ℝ => 2*t)).tendsto 0)
      (s := Set.Ioi 0))

omit [FiniteDimensional ℝ V] in
lemma OffCut.derivative (h : OffCut R S K c x) (v : V) :
    Tendsto (fun t => S t * (2*t * fderiv ℝ (K t) x v)) (𝓝[>] 0)
      (𝓝 (-⟪x-c,v⟫ * amp R (x-c))) := by
  have he := (time_two.mul (h.slope v)).sub (h.value.const_mul ⟪x-c,v⟫)
  rw [zero_mul, zero_sub, ← neg_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [grad_unweight ((h.smooth t ht).differentiable (by norm_num) x)]
  have ht' : 0 < t := ht
  field_simp
  ring

omit [FiniteDimensional ℝ V] in
lemma OffCut.tangent (h : OffCut R S K c x) (hp : ⟪x-c,v⟫ = 0) :
    Tendsto (fun t => S t * fderiv ℝ (K t) x v) (𝓝[>] 0)
      (𝓝 (amp R (x-c) * ampSlope R (x-c) v)) := by
  refine (h.slope v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [grad_unweight ((h.smooth t ht).differentiable (by norm_num) x), hp, mul_zero, zero_mul, add_zero]

lemma OffCut.mixed (h : OffCut R S K c x) (hp : ⟪x-c,v⟫ = 0) (ho : ⟪v,z⟫ = 0) :
    Tendsto (fun t => 2*t * (S t * second (K t) x v z)) (𝓝[>] 0)
      (𝓝 (-⟪x-c,z⟫ * (amp R (x-c) * ampSlope R (x-c) v))) := by
  obtain ⟨a,ha⟩ := h.second_order v z
  have he := (time_two.mul ha).sub ((h.tangent hp).const_mul ⟪x-c,z⟫)
  rw [zero_mul, zero_sub, ← neg_mul] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [second_unweight (h.smooth t ht) _ _ _ _ _ hp ho]
  have ht' : 0 < t := ht
  field_simp
  ring
end
end PolarHeat
