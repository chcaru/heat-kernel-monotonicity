/-
Keep one full fundamental orbit for the positive term.
-/
import ClassicalGroups.ColumnReserve

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

variable {c : ℝ}

theorem fundamental_label (hn : 5 ≤ n) :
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

theorem response_sum (hn : 5 ≤ n) (b : Fin n) (ht : 0 < t) :
    HasSum (response (n:=n) t) (-deriv (ShortTime.F b) t) := by
  have hx : 0 < t/2 := by positivity
  have hm : Summable fun m : Label n => decay t m.val := by
    apply ((mass_sum b hx).mul_left (t/2)⁻¹).of_norm_bounded
    intro m
    rw [Real.norm_eq_abs]
    exact bound_decay (by omega) hx (by linarith) _
  have hh : Function.support (fun m : Label n => decay t m.val) ⊆
      {m : Label n | size m.val ≠ 0} := by
    intro m h e
    exact h (by simp [decay,Transitions.wave,e])
  unfold ShortTime.F
  rw [time_derivative (by omega) b ht,neg_neg,← tsum_subtype_eq_of_support_subset hh]
  exact (hm.subtype _).hasSum

theorem leader (hn : 5 ≤ n) (ht : 0 < t)
    (hc : c*(n:ℝ) ≤ first n * cos (2*π/n)) (hp : 0 ≤ c) :
    ∃ m : Reg n, c*n^3*exp (-(n*t))/(n.factorial:ℝ) ≤ response t m := by
  obtain ⟨m,h1,h2,h3⟩ := fundamental_label hn
  have he : exp (-(n*t)) ≤ exp (-t*first n) := by
    rw [exp_le_exp]
    nlinarith [(first_bounds (show 2 ≤ n by omega)).2.2.1]
  refine ⟨m,?_⟩
  rw [response,decay,Transitions.wave,h1,h2,h3,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := mul_le_mul hc he (exp_pos _).le (le_trans (by positivity) hc)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))]

theorem normal (hn : 14 ≤ n) : 0.8*(n:ℝ) ≤ first n * cos (2*π/n) := by
  have hi : (14:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hf : 0.99*n ≤ first n := by
    rw [first,le_div_iff₀ hp];nlinarith
  have ha : 0.89 ≤ cos (2*π/n) := by
    have h : 2*π/n ≤ 0.45 := by rw [div_le_iff₀ hp];linarith [pi_lt_d2]
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [show (0:ℝ) ≤ 2*π/n by positivity]
  exact le_trans (by linarith) (mul_le_mul hf ha (by norm_num) (first_pos (by omega)).le)

theorem decreasing (hs : Sufficient n b u c) (j : Fin n) (ht : b ≤ n*t)
    (hc : c*(n:ℝ) ≤ first n * cos (2*π/n)) (hhc : 0 ≤ c) :
    deriv (ShortTime.F j) t < 0 := by
  have hp := pos_of_mul_pos_right (show 0 < n*t by linarith [hs.low]) (Nat.cast_nonneg n)
  obtain ⟨m,h⟩ := leader hs.rank hp hc hhc
  have hh := (response_sum hs.rank j hp).add (converges hs t).hasSum
  have he : c*n^3*exp (-(n*t)) ≤ -deriv (ShortTime.F j) t + total n b u t := by
    have hg : HasSum (fun _ : Equiv.Perm (Fin n) => c*n^3*exp (-(n*t)) / (n.factorial:ℝ))
        (c*n^3*exp (-(n*t))) := by
      convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) =>
        c*n^3*exp (-(n*t)) / (n.factorial:ℝ)) using 1
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [← hg.tsum_eq,total,← hh.tsum_eq]
    apply Summable.tsum_le_tsum_of_inj (reorder m) (reorder_inj m)
      (fun p _ => remainder hs ht p) _ hg.summable hh.summable
    intro σ
    exact h.trans ((perm_response m σ t).ge.trans (le_add_of_nonneg_right (loss_nn _ _ _ _)))
  linarith only [he,profit hs t]
end
end HeatKernel.FirstFoot.LateTime.Finite
