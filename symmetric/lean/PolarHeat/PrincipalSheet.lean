/-
Only the principal sheet at a specified contact has to diverge.
This distinction matters in the presence of flat periods.
-/
import PolarHeat.SheetGeometry
import PolarHeat.Weights

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

structure SheetLaw (Q : Submodule ℤ V) (w x v : V) (K J S : ℝ → ℝ) : Prop where
  positive : ∀ t, 0 < t → 0 < K t
  far : ‖x‖ ^ 2 / 2 < cost Q w x →
    Tendsto (fun t => S t * K t) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => S t * J t) (𝓝[>] 0) (𝓝 0)
  regular : cost Q w x = ‖x‖ ^ 2 / 2 → Single Q (x-w) →
    ∃ a b, Tendsto (fun t => S t * K t) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t => S t * J t) (𝓝[>] 0) (𝓝 b)
  variation : cost Q w x = ‖x‖ ^ 2 / 2 → ∀ b,
    HasDerivAt (fun s : ℝ => cost Q w (x + s • v)) b 0 →
    Tendsto (fun t => J t / K t) (𝓝[>] 0) (𝓝 (-b))

variable {Q : Submodule ℤ V} [FiniteDimensional ℝ V] [DiscreteTopology Q]
    {ι : Type*} [Fintype ι] {W : ι → V} {K J : ι → ℝ → ℝ} {S : ℝ → ℝ}

theorem Cutting.domination (h : Cutting L H z ξ)
    (hq : Q ≤ H) (hW : ∀ i, W i ∈ L)
    (i₀ : ι) (hu : Tendsto (fun t => S t * K i₀ t) (𝓝[>] 0) atTop)
    (hs : ∀ t, 0 < t → 0 < S t)
    (hk : ∀ i, SheetLaw Q (W i) (cutPoint z ξ) (z-ξ) (K i) (J i) S) :
    Tendsto (fun t => (∑ i, J i t) / (∑ i, K i t)) (𝓝[>] 0)
      (𝓝 (-(ratio z ξ * ‖z-ξ‖ ^ 2))) := by
  let b := ratio z ξ * ‖z-ξ‖ ^ 2
  let d := -b
  refine (concentrated_ratio (b := fun i t => S t * J i t) (d := d) i₀
    (a := fun i t => S t * K i t) ?_ hu ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht i
    exact mul_pos (hs t ht) ((hk i).positive t ht)
  · intro i
    have hr (a c : ℝ) (ha : Tendsto (fun t => S t * K i t) (𝓝[>] 0) (𝓝 a))
        (hc : Tendsto (fun t => S t * J i t) (𝓝[>] 0) (𝓝 c)) :
        ∃ e, Tendsto (fun t => S t * J i t - d * (S t * K i t)) (𝓝[>] 0) (𝓝 e) :=
      ⟨c - d * a, hc.sub (ha.const_mul _)⟩
    rcases (cost_lower (hq.trans h.sub) (hW i) h.minimizing).eq_or_lt with he | he
    · by_cases hh : W i ∈ H
      · left
        refine ((hk i).variation he.symm _ (h.inside_derivative hq hh he.symm)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (mul_div_mul_left _ _ (hs t ht).ne').symm
      obtain ⟨a,c,ha,hc⟩ := (hk i).regular he.symm (h.outside_single hq (hW i) hh he.symm)
      exact Or.inr (hr a c ha hc)
    exact Or.inr (hr _ _ ((hk i).far he).1 ((hk i).far he).2)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← mul_sum, ← mul_sum, mul_div_mul_left _ _ (hs t ht).ne']
end
end PolarHeat
