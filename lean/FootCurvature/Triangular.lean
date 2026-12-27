/-
The common rows annihilate low orders. Through two extra orders
there is exactly one possible correction for the splitting row.
-/
import FootCurvature.Minors

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

theorem convert_row (σ : ℕ) (t x : ℝ) (r : ℕ) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (hz : ∀ j, j+2 < r → L (pureColumn σ 0 t x j) = 0) :
    L (adjusted σ t x r) = L (pureColumn σ 0 t x r) +
      (r:ℝ)*((r:ℝ)-1)*t*L (pureColumn σ 0 t x (r-2)) := by
  induction r using Nat.strong_induction_on generalizing L with
  | h r ih =>
    match r with
    | 0 => simp [adjusted,pureColumn]
    | 1 => simp [adjusted,pureColumn]
    | r+2 =>
      have hh := ih (r+1) (by omega) (L.comp (lowering t)) (fun j hj => by
        rw [LinearMap.comp_apply,← pureColumn]
        exact hz (j+1) (by omega))
      have hl : L (adjusted σ t x r) = L (pureColumn σ 0 t x r) := by
        rw [ih r (by omega) L (fun j hj => hz _ (by omega))]
        rcases r with _|_|r
        · simp
        · simp
        rw [hz (r+1+1-2) (by omega),mul_zero,add_zero]
      rw [adjusted,map_add,map_smul,smul_eq_mul,hl]
      simp only [LinearMap.comp_apply] at hh
      rw [← pureColumn,← pureColumn] at hh
      rw [hh,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_ofNat]
      cases r with
      | zero => ring
      | succ r =>
        rw [show (r+1+1-2).succ = r+1 by omega]
        ring

end
end HeatKernel.FirstFoot.FootCurvature
