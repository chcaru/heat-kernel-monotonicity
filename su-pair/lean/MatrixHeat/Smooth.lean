/-
The companion table and its determinant are complex polynomial
functions of the matrix entries. This applies at all eigenvalue
multiplicities and does not require smooth eigenvectors.
-/
import MatrixHeat.Companion
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open scoped ContDiff

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem entry_smooth (i j : Fin n) : ContDiff ℂ ∞ (fun M : Mat n => M i j) :=
  (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff

theorem det_smooth {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Mat n → Matrix ι ι ℂ}
    (h : ∀ i j, ContDiff ℂ ∞ (fun M => G M i j)) :
    ContDiff ℂ ∞ (fun M => (G M).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  suffices H : ∀ s : Finset ι, ContDiff ℂ ∞ (fun M => ∏ i ∈ s, G M (σ i) i) from H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiff_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h _ _).mul ih

theorem coeff_smooth (j : Fin n) :
    ContDiff ℂ ∞ (fun M : Mat n => M.charpoly.coeff (consecutive n j)) := by
  have he (M : Mat n) :
      M.charpoly.coeff (consecutive n j) = (-1:ℂ)^(j.val+1) *
        ∑ s ∈ univ.powersetCard (j.val+1),
          (M.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det := by
    simpa only [Fintype.card_fin,consecutive,← Nat.sub_sub,add_comm j.val 1] using
      M.charpoly_coeff_eq_sum_minors (j.val+1) (by simp)
  simp only [he]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro s _
  exact det_smooth (fun _ _ => entry_smooth _ _)

theorem companion_smooth (i j : Fin n) :
    ContDiff ℂ ∞ (fun M : Mat n => companion M i j) := by
  simp only [companion,Matrix.of_apply]
  split
  · exact (coeff_smooth _).neg
  · exact contDiff_const

theorem power_smooth (k : ℕ) (i j : Fin n) :
    ContDiff ℂ ∞ (fun M : Mat n => (companion M ^ k) i j) := by
  induction k generalizing i j with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ k ih =>
    simp only [pow_succ,Matrix.mul_apply]
    exact ContDiff.sum fun _ _ => (ih _ _).mul (companion_smooth _ _)

theorem chi_smooth (hn : 0 < n) (m : Fin n → ℤ) : ContDiff ℂ ∞ (chi hn m) :=
  det_smooth (G := rows hn m) fun i j => power_smooth (exponentAt m i) (lastNode hn) j

end
end HeatKernel.FirstFoot.MatrixHeat
