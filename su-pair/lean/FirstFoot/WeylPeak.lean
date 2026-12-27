/-
A nonnegative trigonometric polynomial attaining its maximum
exactly at a prescribed list of phases modulo whole turns.
-/
import FirstFoot.WeylLocalize

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def matchPhase (x y : ℝ) := zeta x * conj (zeta y)

theorem phase_norm (x y : ℝ) : ‖matchPhase x y‖ = 1 := by
  simp [matchPhase,zeta,norm_osc]

theorem phase_self (x : ℝ) : matchPhase x x = 1 := by
  rw [matchPhase,Complex.mul_conj,Complex.normSq_eq_norm_sq,zeta,norm_osc]
  simp

theorem phase_bounds (x y : ℝ) :
    -1 ≤ (matchPhase x y).re ∧ (matchPhase x y).re ≤ 1 := by
  rw [← abs_le,← phase_norm x y]
  exact Complex.abs_re_le_norm _

theorem phase_unique {x y : ℝ} (h : (matchPhase x y).re = 1) :
    zeta x = zeta y := by
  have hs := Complex.normSq_eq_norm_sq (matchPhase x y)
  rw [Complex.normSq_apply,phase_norm,h] at hs
  have hi : (matchPhase x y).im = 0 := by nlinarith
  have he : matchPhase x y = matchPhase y y := by
    rw [phase_self]
    exact Complex.ext h hi
  apply mul_right_cancel₀ (b := conj (zeta y)) _ he
  simp [zeta,oscillation]

def peak (v u : Vec n) := ∑ i, (1 + (matchPhase (u i) (v i)).re)

theorem peak_cont (v : Vec n) : Continuous (peak v) := by
  unfold peak matchPhase zeta oscillation
  fun_prop

theorem peak_nonneg (v u : Vec n) : 0 ≤ peak v u :=
  sum_nonneg fun i _ => by linarith [(phase_bounds (u i) (v i)).1]

theorem peak_positive (hn : 0 < n) (u : Vec n) : 0 < peak u u := by
  simp only [peak,phase_self,Complex.one_re,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  positivity

theorem peak_equal {v : Vec n} (h : peak v v ≤ peak v u) (i : Fin n) :
    zeta (u i) = zeta (v i) := by
  have he (j : Fin n) : 1 + (matchPhase (u j) (v j)).re ≤
      1 + (matchPhase (v j) (v j)).re := by
    rw [phase_self,Complex.one_re]
    exact add_le_add_right (phase_bounds _ _).2 _
  refine phase_unique (le_antisymm (phase_bounds _ _).2 (le_of_not_gt ?_))
  intro hh
  apply h.not_gt
  exact sum_lt_sum (fun j _ => he j) ⟨i,mem_univ _,by
    rw [phase_self,Complex.one_re]
    linarith⟩

end
end HeatKernel.FirstFoot.Weyl
