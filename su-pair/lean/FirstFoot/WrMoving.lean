/-
Differentiate in space and on every moving path. The two row shifts commute.
-/
import FirstFoot.WrOrders

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n : ℕ} {t v : ℝ}

def Horizontal (F : ℝ → Orders n → ℝ) (t : ℝ) :=
  ∀ w, HasDerivAt (fun s => F s w) (step 1 (F t) w) t

def Moving (F : ℝ → Orders n → ℝ) (t v : ℝ) :=
  ∀ w, HasDerivAt (fun s => F s w) (-step 2 (F t) w + v * step 1 (F t) w) t

theorem Horizontal.more {F : ℝ → Orders n → ℝ} (h : Horizontal F t) (a : ℕ) :
    Horizontal (fun s => step a (F s)) t := by
  intro w
  rw [step_comm 1 a]
  exact HasDerivAt.fun_sum (A := fun i s => F s (shift a w i)) (fun i _ => h _)

theorem Moving.more {F : ℝ → Orders n → ℝ} (h : Moving F t v) :
    Moving (fun s => step 1 (F s)) t v := by
  intro w
  rw [step_comm 2 1]
  have he := HasDerivAt.fun_sum (u := univ) (A := fun i s => F s (shift 1 w i))
    (A' := fun i => -step 2 (F t) (shift 1 w i) + v*step 1 (F t) (shift 1 w i)) (fun i _ => h _)
  rw [sum_add_distrib,sum_neg_distrib,← mul_sum] at he
  exact he

theorem minor_x {p : ℝ → Bank n}
    (h : ∀ k, HasDerivAt (fun y => p y k) (p t (k+1)) t) :
    Horizontal (fun y => minor (p y)) t := by
  intro w
  simp only [step,shifted]
  exact differentiate (p := fun y => p y ∘ w) (d := fun i => p t (w i+1))
    (fun i => h _)

theorem update_deriv (q : Table n) (i : Fin n) (a b : Vec n) (v : ℝ) :
    det (Function.update q i (-a+v • b)) =
      -det (Function.update q i a) + v*det (Function.update q i b) := by
  rw [← neg_one_smul ℝ a]
  change Matrix.detRowAlternating (Function.update q i ((-1:ℝ) • a+v • b)) = _
  rw [Matrix.detRowAlternating.map_update_add,Matrix.detRowAlternating.map_update_smul,
    Matrix.detRowAlternating.map_update_smul,neg_one_smul,smul_eq_mul]
  rfl

theorem minor_t {p : ℝ → Bank n}
    (h : ∀ k, HasDerivAt (fun s => p s k) (-p t (k+2)+v • p t (k+1)) t) :
    Moving (fun s => minor (p s)) t v := by
  intro w
  have he := differentiate (p := fun y => p y ∘ w)
    (d := fun i => -p t (w i+2)+v • p t (w i+1)) (x := t) (fun i => h _)
  simp only [update_deriv,sum_add_distrib,sum_neg_distrib,← mul_sum] at he
  simp only [step,shifted]
  exact he

end Wronskians

end
end HeatKernel.FirstFoot
