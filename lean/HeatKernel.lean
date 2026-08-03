/-
Machine-checked verification of the `n ≥ 4` counterexample from

    "Geodesic monotonicity of heat kernels on SU(n)"

--------------------------------------------------------------------------
WHAT IS VERIFIED HERE
--------------------------------------------------------------------------

Writing `S x = ∑ⱼ xⱼ sin xⱼ` and `M` for the set of minimal directions,
this file proves, with no `sorry` and no numerical evaluation:

  * `xstar_sum`        the witness lies in the Cartan subalgebra, `∑ xⱼ = 0`;
  * `xstar_minimal`    the witness is a minimal direction, i.e. it lies in `M`;
  * `S_xstar_neg`      `S(x*) < 0`;
  * `counterexample`   the three together;
  * `counterexample_pad`  the same, padded by zeros, for every `n = 4 + m`.

Every sign is derived from `3 < π < 4` alone -- mathlib's `Real.pi_gt_three`
and `Real.pi_lt_four`.  Nothing here evaluates a transcendental function
numerically.

--------------------------------------------------------------------------
WHAT IS *NOT* VERIFIED HERE
--------------------------------------------------------------------------

The large-time reduction (Theorem A of the paper), which is what identifies
`sign S` as the obstruction to geodesic monotonicity of the heat kernel, is
NOT formalised.  It needs the Weyl character formula and heat kernels on
compact Lie groups, neither of which is currently in mathlib.

So this file certifies the *arithmetic core* that Theorem A consumes.  It is
not a formalisation of the paper.  Please do not describe the paper as
"formally verified".
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

open Finset

namespace HeatKernel

noncomputable section

/-- `S x = ∑ⱼ xⱼ sin xⱼ`, the large-time obstruction of the paper. -/
def S {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ j, x j * Real.sin (x j)

/-- The witness `x* = (2, 2, 2π-6, 2-2π)`.  Its coordinates sum to zero and
its spread `max - min` is exactly `2π`, so it sits on the boundary of `M`. -/
def xstar : Fin 4 → ℝ := ![2, 2, 2 * Real.pi - 6, 2 - 2 * Real.pi]

/-- A direction `x` is *minimal* when the geodesic `t ↦ exp(tx)` minimises
length on `[0,1]`.  By Lemma 4.1 of the paper this is the linear condition
`⟨wx, ν⟩ ≤ π|ν|²` for every Weyl element `w` and every coroot `ν ∈ Q`.

Here `W = S_n` acts by permuting coordinates and `Q = {ν ∈ ℤⁿ : ∑ νⱼ = 0}`.
Writing `x (w j)` rather than `x (w⁻¹ j)` quantifies over the same set of
constraints, since `w` ranges over the whole group. -/
def IsMinimalDirection {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ (w : Equiv.Perm (Fin n)) (ν : Fin n → ℤ), ∑ j, ν j = 0 →
    ∑ j, x (w j) * (ν j : ℝ) ≤ Real.pi * ∑ j, ((ν j : ℝ)) ^ 2

/-! ### An integer inequality -/

/-- `|m| ≤ m²` for every integer.  This is what makes the coroot lattice,
rather than a general lattice, cooperate. -/
theorem abs_le_sq_int (m : ℤ) : |m| ≤ m ^ 2 := by
  rcases eq_or_ne m 0 with h | h
  · simp [h]
  · have h1 : 1 ≤ |m| := by
      rcases lt_trichotomy m 0 with h' | h' | h'
      · rw [abs_of_neg h']; omega
      · exact absurd h' h
      · rw [abs_of_pos h']; omega
    calc |m| = |m| * 1 := (mul_one _).symm
      _ ≤ |m| * |m| := by
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg m)
      _ = m ^ 2 := by rw [← sq, sq_abs]

theorem abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ ((m : ℝ)) ^ 2 := by
  have h := abs_le_sq_int m
  have h2 : ((|m| : ℤ) : ℝ) ≤ (((m ^ 2 : ℤ)) : ℝ) := by exact_mod_cast h
  push_cast at h2
  exact h2

/-! ### Minimality from a centering bound

The whole of `x* ∈ M` follows from one observation: if every coordinate of
`x` lies within `π` of a common centre `c`, then `x` is minimal.  No cutoff
lemma and no enumeration of the coroot lattice is needed. -/

theorem isMinimalDirection_of_centered {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (hx : ∀ j, |x j - c| ≤ Real.pi) : IsMinimalDirection x := by
  intro w ν hν
  have hpi : (0:ℝ) ≤ Real.pi := Real.pi_pos.le
  -- `∑ νⱼ = 0` lets us recentre at `c` for free.
  have hν' : ∑ j, ((ν j : ℝ)) = 0 := by exact_mod_cast congrArg (fun m : ℤ => (m : ℝ)) hν
  have hshift : ∑ j, x (w j) * (ν j : ℝ) = ∑ j, (x (w j) - c) * (ν j : ℝ) := by
    have : ∑ j, (x (w j) - c) * (ν j : ℝ)
        = (∑ j, x (w j) * (ν j : ℝ)) - c * ∑ j, ((ν j : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hν', mul_zero, sub_zero]
  rw [hshift]
  calc ∑ j, (x (w j) - c) * (ν j : ℝ)
      ≤ ∑ j, Real.pi * |(ν j : ℝ)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc (x (w j) - c) * (ν j : ℝ)
            ≤ |(x (w j) - c) * (ν j : ℝ)| := le_abs_self _
          _ = |x (w j) - c| * |(ν j : ℝ)| := abs_mul _ _
          _ ≤ Real.pi * |(ν j : ℝ)| := by
              exact mul_le_mul_of_nonneg_right (hx (w j)) (abs_nonneg _)
    _ = Real.pi * ∑ j, |(ν j : ℝ)| := by rw [Finset.mul_sum]
    _ ≤ Real.pi * ∑ j, ((ν j : ℝ)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hpi
        exact Finset.sum_le_sum fun j _ => abs_cast_le_sq (ν j)

/-! ### The witness is minimal

The centre is `c = 2 - π`.  The four displacements are `π`, `π`, `3π - 8`
and `-π`, and `|3π - 8| ≤ π` is exactly `2 ≤ π ≤ 4`. -/

theorem xstar_centered (i : Fin 4) : |xstar i - (2 - Real.pi)| ≤ Real.pi := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  rw [abs_le]
  constructor <;> fin_cases i <;> simp [xstar] <;> linarith

theorem xstar_minimal : IsMinimalDirection xstar :=
  isMinimalDirection_of_centered xstar (2 - Real.pi) xstar_centered

/-! ### The witness lies in the Cartan subalgebra -/

theorem xstar_sum : ∑ j, xstar j = 0 := by
  simp only [xstar, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  ring

/-! ### Sign facts, all from `3 < π < 4` -/

theorem cos_two_neg : Real.cos 2 < 0 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  have hmem : Real.pi - 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hpos : 0 < Real.cos (Real.pi - 2) := Real.cos_pos_of_mem_Ioo hmem
  have heq : Real.cos (Real.pi - 2) = -Real.cos 2 := Real.cos_pi_sub 2
  linarith [heq ▸ hpos]

theorem sin_four_neg : Real.sin 4 < 0 := by
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  have hpos : 0 < Real.sin (4 - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have heq : Real.sin 4 = -Real.sin (4 - Real.pi) := by
    have harg : Real.pi + (4 - Real.pi) = 4 := by ring
    have hexp : Real.sin (Real.pi + (4 - Real.pi)) = -Real.sin (4 - Real.pi) := by
      rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
    rw [harg] at hexp
    exact hexp
  linarith

theorem six_sub_two_pi_neg : 6 - 2 * Real.pi < 0 := by
  have h3 := Real.pi_gt_three
  linarith

/-- Sum-to-product: `sin 6 + sin 2 = 2 sin 4 cos 2`. -/
theorem sin_six_add_sin_two : Real.sin 6 + Real.sin 2 = 2 * Real.sin 4 * Real.cos 2 := by
  have e1 := Real.sin_add 4 2
  have e2 := Real.sin_sub 4 2
  norm_num at e1 e2
  linarith

/-- `sin 6 + sin 2 > 0`, because it is `2 sin 4 cos 2` and both factors are
negative. -/
theorem sin_six_add_sin_two_pos : 0 < Real.sin 6 + Real.sin 2 := by
  rw [sin_six_add_sin_two]
  have h1 := sin_four_neg
  have h2 := cos_two_neg
  nlinarith

/-! ### The value of `S` at the witness -/

/-- `S(x*) = (6 - 2π)(sin 6 + sin 2)`.  Pure algebra, once the two angle
reductions `sin(2π-6) = -sin 6` and `sin(2-2π) = sin 2` are made. -/
theorem S_xstar_eq : S xstar = (6 - 2 * Real.pi) * (Real.sin 6 + Real.sin 2) := by
  have h1 : Real.sin (2 * Real.pi - 6) = -Real.sin 6 := by
    rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
  have h2 : Real.sin (2 - 2 * Real.pi) = Real.sin 2 := by
    rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
  simp only [S, xstar, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [h1, h2]
  ring

/-- Equivalently, the closed form quoted in the paper. -/
theorem S_xstar_closed_form :
    S xstar = 2 * (6 - 2 * Real.pi) * Real.cos 2 * Real.sin 4 := by
  rw [S_xstar_eq, sin_six_add_sin_two]; ring

/-- **`S(x*) < 0`.**  A negative number times a positive one. -/
theorem S_xstar_neg : S xstar < 0 := by
  rw [S_xstar_eq]
  exact mul_neg_of_neg_of_pos six_sub_two_pi_neg sin_six_add_sin_two_pos

/-- **The counterexample.**  `x*` sums to zero, is a minimal direction, and
has `S(x*) < 0`. -/
theorem counterexample :
    (∑ j, xstar j = 0) ∧ IsMinimalDirection xstar ∧ S xstar < 0 :=
  ⟨xstar_sum, xstar_minimal, S_xstar_neg⟩

/-! ### Non-vacuity

A formalisation is worthless if the predicate it verifies is trivially
true, or the quantity it signs is trivially negative.  The next two results
rule both out, so `counterexample` above has genuine content. -/

/-- `IsMinimalDirection` is *not* vacuous: the vector `(4,-4,0,0)` has
spread `8 > 2π` and fails it, witnessed by the root `ν = e₁ - e₂`. -/
theorem not_isMinimalDirection_four : ¬ IsMinimalDirection ![(4:ℝ), -4, 0, 0] := by
  intro h
  have hν : ∑ j, (![(1:ℤ), -1, 0, 0]) j = 0 := by decide
  have := h (Equiv.refl (Fin 4)) ![(1:ℤ), -1, 0, 0] hν
  simp [Fin.sum_univ_four] at this
  have h4 := Real.pi_lt_four
  linarith

/-- `S` is *not* everywhere negative on the Cartan subalgebra: it is
positive at `(1,-1,0,0)`, where it equals `2 sin 1`.  So `S_xstar_neg` is a
real constraint on `x*`, not a property of `S` alone. -/
theorem S_pos_somewhere : 0 < S ![(1:ℝ), -1, 0, 0] := by
  have h1 : (0:ℝ) < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  simp only [S, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  rw [Real.sin_neg, Real.sin_zero]
  linarith

/-! ### Padding to every `n ≥ 4`

Appending zeros changes neither the sum nor `S`, and the centre `2 - π`
still works because `|0 - (2 - π)| = π - 2 ≤ π`.  So one four-dimensional
witness refutes every `n ≥ 4` at once. -/

/-- `x*` followed by `m` zeros, a direction in `SU(4 + m)`. -/
def padded (m : ℕ) : Fin (4 + m) → ℝ := Fin.append xstar (fun _ : Fin m => 0)

theorem padded_sum (m : ℕ) : ∑ j, padded m j = 0 := by
  simp only [padded, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simpa using xstar_sum

theorem padded_S (m : ℕ) : S (padded m) = S xstar := by
  simp only [S, padded, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simp

theorem padded_minimal (m : ℕ) : IsMinimalDirection (padded m) := by
  refine isMinimalDirection_of_centered _ (2 - Real.pi) fun j => ?_
  have h3 := Real.pi_gt_three
  have h4 := Real.pi_lt_four
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [padded, Fin.append_left]; exact xstar_centered i
  · rw [padded, Fin.append_right]
    rw [abs_le]
    constructor <;> linarith

/-- **The counterexample in every dimension `n = 4 + m`.** -/
theorem counterexample_pad (m : ℕ) :
    (∑ j, padded m j = 0) ∧ IsMinimalDirection (padded m) ∧ S (padded m) < 0 :=
  ⟨padded_sum m, padded_minimal m, (padded_S m).symm ▸ S_xstar_neg⟩

end

end HeatKernel
