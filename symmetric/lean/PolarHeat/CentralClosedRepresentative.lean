/-
Pass to a closed-cell point while retaining a shortest lift chosen in the open cell.
-/
import PolarHeat.CentralStrictRepresentative
import PolarHeat.CompactPeriods

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {x y : V}

theorem CentralForm.closed_rep (p : CentralForm R L) (w : Weyl R)
    (hx : InCell (corootSpan R) x) (hz : z ∈ L) :
    ∃ y, Nearest (corootSpan R) (x-z) y ∧ InCell (corootSpan R) (z+y) := by
  haveI := discrete_subgroup p.lower
  have ht : Tendsto (fun t : ℝ => t • x - z) (𝓝[<] 1) (𝓝 (x-z)) := by
    simpa using! (((continuous_id.smul continuous_const).sub continuous_const :
      Continuous (fun t : ℝ => t • x - z)).continuousWithinAt
        (s := Set.Iio 1) (x := 1)).tendsto
  obtain ⟨t,hs,ha,hb⟩ := ((ht.eventually (Nearest.local (corootSpan R) (x-z))).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin)).exists
  have h₁ : 0 < t := ha
  have h₂ : t < 1 := hb
  obtain ⟨y,hy⟩ := exists_nearest (corootSpan R) (t • x-z)
  refine ⟨y,hs y hy,p.strict_rep w ?_ hz hy⟩
  intro i
  rw [real_inner_smul_right,abs_mul,abs_of_pos h₁]
  exact (mul_le_of_le_one_right h₁.le (p.coroot_only.strip_bound hx i)).trans_lt h₂
end
end PolarHeat
