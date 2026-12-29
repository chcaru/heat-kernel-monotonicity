/-
The entire spatial differential vanishes at a critical contact.
First the radial inequalities are equalities. Translation along the
Riesz vector then keeps every nearest period tied.
-/
import PolarHeat.Ray
import Mathlib.Analysis.InnerProductSpace.Dual

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V} [DiscreteTopology L] {q : V}
    {F : V → StrongDual ℝ V}

theorem Contact.stationary (h : Contact L q) (hc : Continuous F)
    (hn : ∀ x z, Nearest L x z → F x (x - z) ≤ 0) : F q = 0 := by
  obtain ⟨s, hs, a, ha, ha1, hsum⟩ := h
  let u := (InnerProductSpace.toDual ℝ V).symm (F q)
  have he : ∀ z, Nearest L q z → ⟪u, q - z⟫ = 0 := by
    have heq : ∑ z ∈ s, a z * F q (q - z) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (F q) hsum
    have hh := (sum_eq_zero_iff_of_nonpos (fun z hz =>
      mul_nonpos_of_nonneg_of_nonpos (ha z hz).le (hn q z ((hs z).mp hz)))).mp heq
    intro z hz
    rw [show u = _ from rfl, InnerProductSpace.toDual_symm_apply]
    exact (mul_eq_zero.mp (hh z ((hs z).mpr hz))).resolve_left (ha _ ((hs z).mpr hz)).ne'
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (q + t • u) u ≤ 0 := by
    filter_upwards [(tangent_stability he).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hst ht
    have hle : ∑ z ∈ s, a z • (F (q + t • u) (q + t • u - z)) ≤ (0 : ℝ) :=
      sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (ha z hz).le
        (hn _ z ((hst z).mpr ((hs z).mp hz)))
    have eq : ∑ z ∈ s, a z • (q + t • u - z) = t • u := by
      simp_rw [add_comm q, add_sub_assoc, smul_add]
      rw [sum_add_distrib, hsum, add_zero, ← sum_smul, ha1, one_smul]
    simp_rw [← map_smul] at hle
    rw [← map_sum, eq, map_smul, smul_eq_mul] at hle
    exact nonpos_of_mul_nonpos_right hle (show 0 < t from ht)
  have hlim : Tendsto (fun t : ℝ => F (q + t • u) u) (𝓝[>] 0) (𝓝 (F q u)) := by
    have H : Continuous (fun t : ℝ => F (q + t • u) u) := by fun_prop
    simpa using! (H.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hle : F q u ≤ 0 := le_of_tendsto hlim ht
  have hz : u = 0 := by
    have e : ⟪u, u⟫ = F q u := InnerProductSpace.toDual_symm_apply
    rw [real_inner_self_eq_norm_sq] at e
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  have hF := congrArg (InnerProductSpace.toDual ℝ V) hz
  simpa [u] using hF
end
end PolarHeat
