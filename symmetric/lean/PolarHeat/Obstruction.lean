/-
The finite-exception test for a fixed directional derivative.
The series is before grouping, so multiplicities and ties are
retained. The limiting ratio uses all sheets of the cover.
-/
import PolarHeat.BranchComparison

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

/-- Absolute spectral expansion of each first derivative. -/
structure RegularKernel (L : Submodule ℤ V) (K : ℝ → V → ℝ) : Prop where
  periodic : ∀ t, 0 < t → Periodic L (K t)
  smooth : ∀ t, 0 < t → ContDiff ℝ 1 (K t)
  expansion : ∀ x v : V, ∃ (ι : Type) (D : HeatSeries ι),
    ∀ t, 0 < t → fderiv ℝ (K t) x v = D.value t

variable {K : ℝ → V → ℝ}

def good (L : Submodule ℤ V) (K : ℝ → V → ℝ) := {t | 0 < t ∧ Radial L (K t)}

lemma RegularKernel.test (h : RegularKernel L K) {x v : V}
    (hz : ∀ t ∈ good L K, fderiv ℝ (K t) x v = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), fderiv ℝ (K t) x v ≠ 0) :
    (good L K).Finite := by
  obtain ⟨ι,D,hD⟩ := h.expansion x v
  refine (D.finite_zeros ?_).subset fun t ht => ⟨ht.1, (hD t ht.1).symm.trans (hz _ ht)⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hp
  rwa [← hD t hp]

theorem Cutting.finite (h : Cutting L H z ξ) (hk : RegularKernel L K)
    {a : ℝ → ℝ} (hl : Tendsto (fun t => a t * fderiv ℝ (K t) (cutPoint z ξ) (z-ξ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖ ^ 2)))) :
    (good L K).Finite := by
  refine hk.test (x := cutPoint z ξ) (v := z-ξ) (fun t ht =>
    h.forced ht.2 (hk.periodic t ht.1) ((hk.smooth t ht.1).differentiable one_ne_zero _).hasFDerivAt) ?_
  filter_upwards [hl.eventually (gt_mem_nhds (neg_neg_of_pos h.positive))] with t ht
  intro he
  rw [he, mul_zero] at ht
  exact lt_irrefl _ ht

theorem Cutting.exclude [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {ι : Type} [Fintype ι] {W : ι → V} {A J : ι → ℝ → ℝ} {S : ℝ → ℝ}
    (h : Cutting L H z ξ) (hn : ξ ≠ 0) (hq : Q ≤ H) (hξ : (2 : ℝ) • ξ ∈ Q)
    (hW : ∀ i, W i ∈ L) (i₀ : ι) (h₀ : W i₀ = 0)
    (hs : ∀ t, 0 < t → 0 < S t)
    (hb : ∀ i, Branch Q (W i) (cutPoint z ξ) (z-ξ) (A i) (J i) S)
    (hk : RegularKernel L K)
    (he : ∀ t, 0 < t → K t (cutPoint z ξ) = ∑ i, A i t)
    (hd : ∀ t, 0 < t →
      2 * t * fderiv ℝ (K t) (cutPoint z ξ) (z-ξ) = ∑ i, J i t) :
    (good L K).Finite := by
  refine h.finite hk (a := fun t => 2*t / K t (cutPoint z ξ))
    ((h.ratio_limit hn hq hξ hW i₀ h₀ hs hb).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hd t ht, ← he t ht, div_mul_eq_mul_div]
end
end PolarHeat
