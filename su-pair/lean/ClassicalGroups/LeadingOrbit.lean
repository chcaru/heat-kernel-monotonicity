/-
Counting one full fundamental-weight orbit with its actual Weyl dimension.
-/
import ClassicalGroups.PositiveRemainder

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def prize (n : ℕ) (t : ℝ) := 0.8*(n:ℝ)^3*exp (-(n*t))

theorem fundamental_label (hn : 49 ≤ n) :
    ∃ p : Reg n, size p.val.val ^ 2 = (n:ℝ)^2 ∧ casimir p.val.val = first n ∧
      cosine 1 p.val.val = cos (2*π/n) := by
  have hp : 0 < n := by omega
  obtain ⟨p,c,hc⟩ := representative hp (band n 1)
  have hs : size p.val ≠ 0 := by
    rw [hc,nonsingular]
    exact fun i j e => (band_inc n 1).injective (add_right_cancel e)
  refine ⟨⟨p,hs⟩,?_,?_,?_⟩
  · let j : Fin n := ⟨1,by omega⟩
    have he : band n 1 = base n + left j := by
      ext i
      simp [band,base,left,j,Fin.lt_def];split <;> ring
    have hh := left_choose j
    rw [D,show j.val = 1 by rfl,Nat.choose_one_right] at hh
    change size p.val ^ 2 = _
    rw [hc,size_shift,he,← sq_abs,hh]
  · change casimir p.val = _
    rw [hc,energy_shift hp,band_energy hp (by omega),first]
    push_cast;ring
  change cosine 1 p.val = _
  rw [hc,cos_shift hp,band_phase hp (Or.inl rfl)]

def reorder (m : Reg n) (σ : Equiv.Perm (Fin n)) : Reg n :=
  ⟨⟨m.val.val ∘ σ,by rw [show ∑ i, (m.val.val ∘ σ) i = ∑ i, m.val.val i from Equiv.sum_comp _ _];exact m.val.property⟩,
    (nonsingular _).mpr (((nonsingular _).mp m.property).comp σ.injective)⟩

theorem reorder_inj (m : Reg n) : Function.Injective (reorder m) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply (nonsingular _).mp m.property
  exact congrArg (fun p : Reg n => p.val.val i) h

theorem perm_response (m : Reg n) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    response t (reorder m σ) = response t m := by
  change decay t (m.val.val ∘ σ) = _
  rw [response,decay,decay,Transitions.wave,Transitions.wave,Torus.casimir_permute,
    permute,cosine,cosine,show ∑ i, (m.val.val ∘ σ) i = ∑ i, m.val.val i from Equiv.sum_comp _ _]

theorem prize_le (hn : 49 ≤ n) (ht : 0 < t) :
    ∃ m : Reg n, prize n t/(n.factorial:ℝ) ≤ response t m := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  obtain ⟨m,h1,h2,h3⟩ := fundamental_label hn
  have hf : 0.9*n ≤ first n := by
    rw [first,le_div_iff₀ hp];nlinarith
  have ha : 0.9 ≤ cos (2*π/n) := by
    have h : 2*π/n ≤ 0.2 := by rw [div_le_iff₀ hp];linarith [pi_lt_four]
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [show (0:ℝ) ≤ 2*π/n by positivity]
  have he : exp (-(n*t)) ≤ exp (-t*first n) := by
    rw [exp_le_exp]
    nlinarith [(first_bounds (show 2 ≤ n by omega)).2.2.1]
  refine ⟨m,?_⟩
  rw [prize,response,decay,Transitions.wave,h1,h2,h3,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul hf (mul_le_mul ha (mul_le_mul_of_nonneg_left he
    (sq_nonneg _)) (by positivity) (by linarith)) (by positivity) (first_pos (by omega)).le)
  linarith only [show 0 ≤ (n:ℝ)^3 * exp (-(n*t)) by positivity]
end
end HeatKernel.FirstFoot.LateTime
