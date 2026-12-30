/-
The reciprocal of the even lattice at arbitrary scale, including all non-integral translates.
-/
import PolarHeat.SignedWeights
import PolarHeat.HalfPeriods
import PolarHeat.SignedPairing

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff

variable {b : Fin 4 → V}
namespace Chart

theorem exact_dual (h : Chart r f) (x : V) : integerOn (even f) x ↔ r • x ∈ half f := by
  have he (i) : entry r f (r • x) i = ⟪x,f i⟫ := by
    rw [entry,rescale,real_inner_smul_left,real_inner_smul_right,
      inv_mul_cancel_left₀ h.positive.ne',real_inner_comm]
  constructor
  · intro hx
    refine h.half_of (fun i => ?_) ?_
    · obtain ⟨b,hb⟩ := hx _ (diff_mem f i 0)
      exact ⟨b,by rw [he,he,← inner_sub_right,hb]⟩
    obtain ⟨a,ha⟩ := hx _ (sum_mem f 0 0)
    exact ⟨a,by rw [he,two_mul,← inner_add_right,ha]⟩
  intro hx
  rw [h.on_even,on_cube,on_cube]
  by_cases hz : r • x ∈ cube f
  · left;intro i; rw [← he];exact h.cube_entry hz _
  right
  intro i
  obtain ⟨k,hk⟩ := h.half_entry hx hz i
  exact ⟨k,by rw [inner_sub_left,h.spin_value,← he,hk];ring⟩

end Chart
end
end PolarHeat.ClassicalType
