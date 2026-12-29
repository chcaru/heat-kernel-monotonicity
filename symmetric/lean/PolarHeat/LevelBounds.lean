/-
A countable rate set and a uniform summable majorant at every positive time.
-/
import PolarHeat.OrthogonalTests

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {ι : Type} {D : Spectrum V ι} {r t : ℝ} {x u v : V}
    {L : Submodule ℤ V} {κ : Type} [Fintype κ] {R : κ → Factor V}


namespace Spectrum

variable {D : Spectrum V ι}

omit [InnerProductSpace ℝ V] in
theorem countable (D : Spectrum V ι) : Countable (Set.range D.rate) := by
  haveI : Countable ι := by
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion (fun n : ℕ => (D.finite n).countable)).mono ?_
    intro i _
    obtain ⟨n,h⟩ := exists_nat_gt (D.rate i)
    exact Set.mem_iUnion.mpr ⟨n,h.le⟩
  exact Set.countable_coe_iff.mpr (Set.countable_range _)

lemma Positive.major (p : D.Positive) (r : ℝ) (x : V) :
    ‖D.layer r x‖ ≤ D.layer r 0 := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [p.mode,p.mode,inner_zero_right,cos_zero,mul_one,norm_mul,Real.norm_eq_abs,abs_of_nonneg
    (p.nonneg i)]
  exact mul_le_of_le_one_right (p.nonneg _) (abs_cos_le_one _)

lemma on_range [FiniteDimensional ℝ V] (D : Spectrum V ι) (x : V) (ht : 0 < t) :
    HasSum (fun r : Set.range D.rate => D.layer r x * exp (-r.val*t)) (D.profile t x) := by
  refine (hasSum_subtype_iff_of_support_subset (s := Set.range D.rate)
    (f := fun r => D.layer r x * exp (-r*t)) ?_).mpr ((D.extract x).2 t ht)
  exact fun r hr => by_contra fun hn => hr (mul_eq_zero_of_left ((D.extract x).1 r hn) _)

end Spectrum
end
end PolarHeat
