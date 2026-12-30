/-
Full span of the signed systems and the extra period.
-/
import PolarHeat.HalfBounds
import PolarHeat.ExcludedSpan
import PolarHeat.SignedDuality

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

open Deck

lemma Family.full_span (h : Family r s l m f R) (hs : Simple R) : curved R = ⊤ := by
  have hc := coroots_curved R
  have h₁ := ((h.span_iff hs).mp hc).1
  apply top_unique
  rw [← h.spans]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have he : (2:ℝ) • f i ∈ curved R := by
    rw [two_smul]
    exact h₁ (Submodule.subset_span ⟨i,i,rfl⟩)
  exact ((curved R).smul_mem_iff two_ne_zero).mp he

lemma Chart.half_out (h : Chart r f) : ¬half f ≤ cube f :=
  fun e => h.halfSum_out (e (Submodule.mem_sup_right (Submodule.subset_span rfl)))

end
end PolarHeat.ClassicalType
