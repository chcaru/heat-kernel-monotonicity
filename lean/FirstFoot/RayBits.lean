/-
Summable Bernoulli tails for arrays that need not be periodic.
-/
import FirstFoot.RayLaurent
import FirstFoot.ContourData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

def Gaps (X U : ℤ → ℝ) : Prop := ∀ i, X (i-1) < U i ∧ U i < X i
def Tails (U : ℤ → ℝ) : Prop := ∀ x, Summable (odds U x)
def pair (U : ℤ → ℝ) (x : ℝ) (j : ℕ) :=
  (bern (exp_pos (rightArg U x j))).plus (bern (exp_pos (leftArg U x j))).flip
def trunc (U : ℤ → ℝ) (x : ℝ) := partialLaw (pair U x)
def phase (U : ℤ → ℝ) (x t : ℝ) := ∑' i, angleTerm U x t i
def step (U : ℤ → ℝ) (x t : ℝ) (j : ℕ) :=
  atom t (rightArg U x j) + -atom t (leftArg U x j)

variable {X U : ℤ → ℝ} {n : ℕ} {T t : ℝ}

theorem Gaps.strict (h : Gaps X U) : StrictMono U := by
  apply strictMono_int_of_lt_succ
  intro i
  exact (h i).2.trans (by simpa using (h (i+1)).1)

theorem Gaps.tails (h : Gaps X U) (hr : OrderedLift n T X) (ht : 0 < T) : Tails U := by
  intro x
  refine Summable.of_nonneg_of_le (fun i => (odds_pos _ _ i).le) ?_
    ((hr.summable_odds ht x).mul_left (exp (2*T)))
  intro i
  unfold odds
  split
  next hi =>
    rw [← exp_add,exp_le_exp]
    linarith only [(h i).2,ht]
  next hi =>
    have hn := hr.degree_pos ht
    have he := hr.strict.monotone (show i ≤ i-1+n by omega)
    rw [hr.shift] at he
    rw [← exp_add,exp_le_exp]
    linarith only [(h i).1,he]

theorem exchange (U : ℤ → ℝ) (x c : ℝ) (i : ℕ) :
    Change (x-c) (pair U c i) (pair U x i) := by
  refine Change.plus ?_ (Change.flipped ?_)
  · exact Change.factor (show x-c+rightArg U c i = rightArg U x i by unfold rightArg; ring)
  exact Change.factor (show -(x-c)+leftArg U c i = leftArg U x i by unfold leftArg; ring)

theorem exchange_trunc (U : ℤ → ℝ) (x c : ℝ) (k : ℕ) :
    Change (x-c) (trunc U c k) (trunc U x k) := by
  induction k with
  | zero => exact Change.at_point _
  | succ k ih => exact ih.plus (exchange U x c k)

theorem step_faces (ht : t ∈ Heights) (U : ℤ → ℝ) (x : ℝ) (i : ℕ) :
    (pair U x i).Faces t (step U x t i) :=
  (bern_face ht (rightArg U x i)).plus (bern_face ht (leftArg U x i)).flip

theorem trunc_faces (ht : t ∈ Heights) (U : ℤ → ℝ) (x : ℝ) (k : ℕ) :
    (trunc U x k).Faces t (∑ i ∈ range k, step U x t i) := by
  choose r hr using step_faces ht U x
  exact ⟨_,partial_polar hr k⟩

namespace Tails

variable (h : Tails U)
include h

theorem active (x : ℝ) : Active (pair U x) := by
  refine (OrderedLift.active_bern ?_).plus (OrderedLift.active_bern ?_).flip
  · have hi : Function.Injective (fun j : ℕ => (j:ℤ)+1) := by
      intro i j he
      dsimp at he
      omega
    refine ((h x).comp_injective hi).congr fun j => ?_
    simp [odds,rightArg]
  have hi : Function.Injective (fun j : ℕ => -(j:ℤ)) := by
    intro i j he
    dsimp at he
    omega
  refine ((h x).comp_injective hi).congr fun j => ?_
  simp [odds,leftArg]

def law (x : ℝ) := (h.active x).law

theorem swap (x c : ℝ) : Change (x-c) (h.law c) (h.law x) :=
  Change.limit _ _ (exchange U x c)

theorem terms (x : ℝ) (ht : t ∈ Heights) : HasSum (angleTerm U x t) (phase U x t) := by
  suffices Summable (angleTerm U x t) from this.hasSum
  have hpos (y : ℝ) : 0 < atom t y := sub_pos.mpr (arctan_lt_pi_div_two _)
  refine Summable.of_norm_bounded ((h x).mul_left (2/(1+cos t))) ?_
  intro i
  rw [Real.norm_eq_abs,odds]
  split
  next hi =>
    rw [angleTerm_neg hi ht,abs_neg,abs_of_pos (hpos _)]
    exact Atom.bound ht _
  next hi =>
    rw [angleTerm,if_neg hi,sub_zero,abs_of_pos (hpos _)]
    exact Atom.bound ht _

theorem steps (x : ℝ) (ht : t ∈ Heights) : HasSum (step U x t) (phase U x t) := by
  refine (paired_series (h.terms x ht)).congr_fun fun j => ?_
  rw [angleTerm_neg (show -(j:ℤ) ≤ 0 by omega) ht]
  simp [step,rightArg,leftArg,angleTerm,show ¬(j:ℤ)<0 by omega]

theorem faces (x : ℝ) (ht : t ∈ Heights) : (h.law x).Faces t (phase U x t) :=
  (h.active x).faces (step_faces ht U x) (h.steps x ht).tendsto_sum_nat

end Tails

end RayCount

end
end HeatKernel.FirstFoot
