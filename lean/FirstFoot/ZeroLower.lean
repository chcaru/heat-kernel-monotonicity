/-
The lower zeros are specified by the determinant and one period sum.
-/
import FirstFoot.ZeroWitness

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {T y : ℝ} {X Y : ℤ → ℝ} {ht : 0 < T}

def Lower (m : ℕ) (T : ℝ) (X : ℤ → ℝ) :=
  OrderedLift m T X ∧ trace m X = m*T ∧ ∀ i, (common m m).eval T (X i) = 0

theorem lower_iff (h : Good m 0 y) (hm : 0 < m) :
    Lower m T X ↔ Roots m 0 (m+1) y ht X := by
  have he : (bank m (m+1+1) y 0).eval T = (common m m).eval T :=
    even_shift m 0 m ht y
  constructor
  · rintro ⟨hr,hs,hz⟩
    obtain ⟨U,hu⟩ := at_time ht hm (h T ht)
    have hn : ∀ i, ∃ j, U j = X i := by
      intro i
      apply (hu.detects _).mp
      change (bank m (m+1+1) y 0).eval T (X i) = 0
      rw [he,hz]
    have hv := unique_labels ht hr hu.row (hs.trans (by simpa using hu.trace_sum.symm)) hn
    rw [hv]
    exact hu
  intro hX
  refine ⟨hX.row,by simpa using hX.trace_sum,fun i => ?_⟩
  rw [← he]
  exact (hX.detects _).mpr ⟨_,rfl⟩

end ThetaRows

end
end HeatKernel.FirstFoot
