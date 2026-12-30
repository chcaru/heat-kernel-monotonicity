/-
A finite transversal and the diameter give a single bounded domain of polar parameters.
-/
import PolarHeat.SheetIdentification
import PolarHeat.CosetSystem

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {F : Submodule ℝ T} (h : M.Flat F)

open Set PolarQuotient Metric
variable [FiniteDimensional ℝ T] {r : ℝ} {a b c : M.Disk F r}

variable [CompactSpace X]

/-- A compact set of parameters large enough to choose representatives locally. -/
structure Panel (h : M.Flat F) (Q : Submodule ℤ F) where
  lo : corootSpan (M.roots h) ≤ Q
  I : Type
  fin : Finite I
  W : I → F
  tr : Transversal (M.periods h) Q W
  r : ℝ
  near : ∀ x : F, ∃ z ∈ Q, ‖x-z‖ < r

variable {Q : Submodule ℤ F} {ι : Type} [Finite ι] {W : ι → F}

include q in
theorem panel_exists (lo : corootSpan (M.roots h) ≤ Q)
    (tr : Transversal (M.periods h) Q W) : Nonempty (Panel h Q) := by
  obtain ⟨C,hc⟩ := (finite_range W).isCompact.isBounded.subset_closedBall (0:F)
  refine ⟨lo,ι,inferInstance,W,tr,diam (Set.univ : Set X) + C + 1,?_⟩
  intro x
  obtain ⟨v,he,hn⟩ := q.shortest (q.exp x)
  have hh : M.point x = M.point v := by rw [← q.image,← q.image,he]
  obtain ⟨z,hz,hd⟩ := M.same_point h x v hh
  obtain ⟨i,hi⟩ := tr.complete z hz
  have hw := hc (mem_range_self (f := W) i)
  rw [mem_closedBall,dist_zero_right] at hw
  refine ⟨_,hi,?_⟩
  rw [show x - (z-W i) = x-z + W i by abel]
  exact lt_of_le_of_lt ((norm_add_le _ _).trans
    (add_le_add ((hd.trans hn).le.trans
      (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))) hw))
    (lt_add_one _)
end Orbit
end SymmetricPair
end
end PolarHeat
