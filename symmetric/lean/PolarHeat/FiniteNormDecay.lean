/-
Bound a finite Hilbert norm with no prefactor in the final estimate.
-/
import PolarHeat.AbsorbConstant

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

lemma finite_norm {ι : Type} [Fintype ι] {b : ι → ℝ} {A : ℝ}
    (hb : ∀ i, |b i| ≤ A) (ha : 0 ≤ A) :
    Real.sqrt (∑ i, b i ^ 2) ≤ Real.sqrt (Fintype.card ι) * A := by
  have h : (∑ i, b i ^ 2) ≤ ∑ _ : ι, A ^ 2 :=
    Finset.sum_le_sum fun i _ => (sq_le_sq.mpr ((hb i).trans (le_abs_self _)))
  apply (sqrt_le_sqrt h).trans
  simp [sqrt_mul (Nat.cast_nonneg _),sqrt_sq ha]

end Stencil
end
end PolarHeat.Geometry
