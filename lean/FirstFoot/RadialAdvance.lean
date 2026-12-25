/-
The repeated origin leaves just two terms in the turn expansion of the same variation.
-/
import FirstFoot.RadialLower

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ}

theorem anchor (d σ : ℕ) (t x z : ℝ) :
    pairRows d σ t x 0 z d 0 =
      join (pureColumn σ z t x 0) (core (d+1) σ t x) := by
  rw [pairRows,core_more]

theorem duplicate (d σ : ℕ) (t x z : ℝ) (i : Fin d) :
    let p := pairRows d σ t x 0 z d 0
    rowsAt (advance p t) i.succ.succ = rowsAt p i.castSucc.succ := by
  have he : consecutive (d+1) i.castSucc = consecutive (d+1) i.succ + 1 := by
    simp only [consecutive,Fin.val_castSucc,Fin.val_succ]
    omega
  simp only [anchor,rowsAt,advance,join,Fin.cons_succ,core,he,pureColumn]

theorem amend0 (d σ : ℕ) (t x z : ℝ) :
    let p := pairRows d σ t x 0 z d 0
    Function.update (rowsAt p) 0 (rowsAt (advance p t) 0) =
      rowsAt (pairRows d σ t x 0 z d 1) := by
  funext i
  cases i using Fin.cases <;> simp [rowsAt,advance,pairRows,join,pureColumn]

theorem amend1 (d σ : ℕ) (t x z : ℝ) :
    let p := pairRows d σ t x 0 z d 0
    let j : Fin (d+2) := (0:Fin (d+1)).succ
    Function.update (rowsAt p) j (rowsAt (advance p t) j) =
      rowsAt (pairRows d σ t x 0 z (d+1) 0) := by
  funext i
  cases i using Fin.cases
  · simp [rowsAt,pairRows,join]
  next i =>
    cases i using Fin.cases <;> simp only [Function.update_apply,rowsAt,advance,pairRows,join,
      pureColumn,Fin.succ_inj,Fin.succ_ne_zero,Fin.cons_zero,Fin.cons_succ,↓reduceIte]

theorem by_turns (d σ : ℕ) (t x z : ℝ) :
    let p := pairRows d σ t x 0 z d 0
    change (rowsAt p) (rowsAt (advance p t)) =
      pairDet d σ t x 0 z d 1 + pairDet d σ t x 0 z (d+1) 0 := by
  dsimp only
  rw [change,Fin.sum_univ_succ,Fin.sum_univ_succ,amend0,amend1,sum_eq_zero]
  · rw [add_zero]
    rfl
  intro i _
  rw [duplicate]
  apply repeated_row
  intro h
  have he := congrArg Fin.val h
  simp at he

end Radial

end
end HeatKernel.FirstFoot
