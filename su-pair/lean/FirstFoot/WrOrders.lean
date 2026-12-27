/-
Differentiation of minors indexed by arbitrary lists of derivative orders.
-/
import FirstFoot.WrJacobi

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n : ℕ}

def form (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec n) ℝ :=
  ⟨Matrix.detRowAlternating.toMultilinearMap,
    Continuous.matrix_det (A := fun p : Table n => Matrix.of p) continuous_id⟩

theorem differentiate {x : ℝ} {p : ℝ → Table n} {d : Table n}
    (h : ∀ i, HasDerivAt (fun y => p y i) (d i) x) :
    HasDerivAt (fun y => det (p y)) (∑ i, det (Function.update (p x) i (d i))) x := by
  have hd : HasDerivAt p d x := hasDerivAt_pi.mpr h
  have hp := ((form n).hasFDerivAt (p x)).comp_hasDerivAt x hd
  rw [ContinuousMultilinearMap.linearDeriv_apply] at hp
  exact hp

abbrev Orders (n : ℕ) := Fin n → ℕ
abbrev Bank (n : ℕ) := ℕ → Vec n

def minor (p : Bank n) (w : Orders n) := det (p ∘ w)
def shift (a : ℕ) (w : Orders n) (i : Fin n) := Function.update w i (w i+a)
def step (a : ℕ) (F : Orders n → ℝ) (w : Orders n) := ∑ i, F (shift a w i)

theorem shift_comm (a b : ℕ) (w : Orders n) (i j : Fin n) :
    shift a (shift b w i) j = shift b (shift a w j) i := by
  unfold shift
  by_cases h : i = j
  · subst j
    simp only [Function.update_self,Function.update_idem,add_right_comm (w i) b a]
  · rw [Function.update_of_ne (Ne.symm h),Function.update_of_ne h,Function.update_comm h]

theorem step_comm (a b : ℕ) (F : Orders n → ℝ) : step a (step b F) = step b (step a F) := by
  funext w
  unfold step
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg F (shift_comm b a w j i)

theorem shifted (p : Bank n) (w : Orders n) (a : ℕ) (i : Fin n) :
    minor p (shift a w i) = det (Function.update (p ∘ w) i (p (w i+a))) := by
  unfold minor shift
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

end Wronskians

end
end HeatKernel.FirstFoot
