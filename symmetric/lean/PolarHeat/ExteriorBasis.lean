/-
The permutation orbit hits every standard three-vector.
-/
import PolarHeat.ExteriorProjection

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {M : Submodule ℝ (J → ℝ)} {v : J → ℝ} {D : G} {S T : J}

theorem match_rows (S T : J) :
    ∃ σ : Equiv.Perm Nine, ∀ i, σ (rows S i) = rows T i := by
  let e := (S.val.orderIsoOfFin (size S)).toEquiv
  let f := (T.val.orderIsoOfFin (size T)).toEquiv
  let a := e.symm.trans f
  refine ⟨a.extendSubtype, fun i => ?_⟩
  change a.extendSubtype (e i) = (f i).val
  rw [Equiv.extendSubtype_apply_of_mem _ _ (e i).property]
  change (f (e.symm (e i))).val = _
  rw [e.symm_apply_apply]

theorem Stable.basis (h : Stable M) (hv : v ∈ M) (hs : v S ≠ 0) (T : J) :
    Pi.single T 1 ∈ M := by
  obtain ⟨σ,hσ⟩ := match_rows T S
  apply h.single (h.orthogonal (permutation σ) hv)
  have e : ∀ U, exterior 3 (perm σ) T U = (1 : Matrix J J ℝ) S U := fun U => by
    rw [← exterior_one]
    change ((perm σ).submatrix (rows T) (rows U)).det = _
    have he : (perm σ).submatrix (rows T) (rows U) = (1:G).submatrix (rows S) (rows U) := by
      ext i j
      change (1:G) (σ (rows T i)) (rows U j) = _
      rw [hσ]; rfl
    rw [he]; rfl
  change ∑ U, exterior 3 (perm σ) T U * v U ≠ 0
  simpa [e,Matrix.one_apply] using hs

end
end PolarHeat.Grassmann
