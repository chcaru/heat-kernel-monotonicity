/-
Late-time comparison after removing three nonnegative orbits.
-/
import ClassicalGroups.ReducedSum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

variable {c : ℝ} {i j : Fin n}

theorem restored (hs : Reduced n b u c i j) (ht : b ≤ n*t) (m : Reg n) :
    0 ≤ response t m + due b u t i j m := by
  have hn := hs.rank
  by_cases h : 0 ≤ response t m
  · exact add_nonneg h (due_nn b u t hs.distinct m)
  have hp : 0 < n := by omega
  have he : cosine 1 m.val.val < 0 := by
    by_contra! he
    apply h
    rw [response,decay,Transitions.wave]
    have := energy_nonneg (show 2 ≤ n by omega) m.property
    positivity
  have hc : cosine 1 (base n+draw (amounts m)) < 0 := by
    obtain ⟨c,hform⟩ := form m
    have hh : cosine 1 m.val.val = cosine 1 (sorted m) := by
      rw [sorted,cosine,cosine,show ∑ i, (m.val.val ∘ Tuple.sort m.val.val) i =
        ∑ i, m.val.val i from Equiv.sum_comp _ _]
    rwa [hh,hform,cos_shift hp] at he
  rw [add_comm,← neg_le_iff_add_nonneg,orbit_cost hp,due,charge,encode]
  rw [← canon_draw m] at hc ⊢
  have hw : 2 ≤ boxes (canon m) := by
    apply le_trans _ (neg_mark hp _ hc)
    unfold mark;omega
  rw [credit_zero b u hs.left hs.right hw,sub_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pay hp b u m) (by positivity)) (fee_nn _ _ _ _))
  have hh := mul_le_mul_of_nonneg_right (energy hn hs.low hs.tilt ht _ hc)
    (show 0 ≤ D (draw (canon m))^2/(n.factorial:ℝ) by positivity)
  rw [decay,Transitions.wave]
  unfold C D at *
  simp only [sq_abs,div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem late_reduced (hs : Reduced n b u c i j) (k : Fin n) (ht : b ≤ n*t)
    (hc : c*(n:ℝ) ≤ first n * cos (2*π/n)) (hhc : 0 ≤ c) :
    deriv (ShortTime.F k) t < 0 := by
  have hp := pos_of_mul_pos_right (show 0 < n*t by linarith [hs.low]) (Nat.cast_nonneg n)
  obtain ⟨m,h⟩ := leader hs.rank hp hc hhc
  have hh := (response_sum hs.rank k hp).add (due_sum hs t).hasSum
  have he : c*n^3*exp (-(n*t)) ≤ -deriv (ShortTime.F k) t + (∑' m, due b u t i j m) := by
    have hg : HasSum (fun _ : Equiv.Perm (Fin n) => c*n^3*exp (-(n*t)) / (n.factorial:ℝ))
        (c*n^3*exp (-(n*t))) := by
      convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) =>
        c*n^3*exp (-(n*t)) / (n.factorial:ℝ)) using 1
      rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [← hg.tsum_eq,← hh.tsum_eq]
    apply Summable.tsum_le_tsum_of_inj (reorder m) (reorder_inj m)
      (fun p _ => restored hs ht p) _ hg.summable hh.summable
    intro σ
    exact h.trans ((perm_response m σ t).ge.trans (le_add_of_nonneg_right (due_nn _ _ _ hs.distinct _)))
  linarith only [he,excess hs t]
end
end HeatKernel.FirstFoot.LateTime.Finite
