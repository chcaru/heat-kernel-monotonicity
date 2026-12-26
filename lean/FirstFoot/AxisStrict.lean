/-
Strict separation at every integer and half-integer fold.
-/
import FirstFoot.LowerCover

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n edge : ℕ} (m : Motion n edge) {a i j : ℤ} {T : ℝ}

theorem fold_span (ht : 0 < T) (ha : -1 ≤ a) (ha' : a ≤ n-2)
    (hi : i = (a+1)/2) (hj : j = (a+n)/2) :
    0 < centerSpan (m.X T) a i j := by
  have hn := m.degree
  have he := m.terminal_center ha ha'
  have h₀ := he i (mem_reps.mpr (by omega))
  have h₁ := he j (mem_reps.mpr (by omega))
  have hl : 0 < profile n m.turn.val a i - profile n m.turn.val a j := by
    have hv := m.turn.half hn
    have hp := m.turn.pos
    unfold profile
    split_ifs <;> first | omega | linarith only [hv,hp]
  apply m.strict_centers ht (fun t h =>
    (m.folded ha ha' h).range (m.row t h).toOrderedLift (by omega) hi hj)
  obtain ⟨t,ht',h⟩ := ((eventually_ge_atTop T).and
    ((h₀.sub h₁).eventually (eventually_gt_nhds hl))).exists
  refine ⟨t,ht',?_⟩
  rw [← sub_div] at h
  rw [lt_div_iff₀ (ht.trans_le ht'),zero_mul] at h
  exact h

theorem fold_accel (ht : 0 < T) (ha : -1 ≤ a) (ha' : a ≤ n-2)
    (hi : i = (a+1)/2) (hj : j = (a+n)/2) :
    pairCenter (m.F T) a j < 0 ∧ 0 < pairCenter (m.F T) a i := by
  have hn := m.degree
  have hr := m.row T ht
  have hs := (m.folded ha ha' ht).range hr.toOrderedLift (by omega) hi hj
  have hw := m.fold_span ht ha ha' hi hj
  refine ⟨?_,hs.strict hr (m.law T ht) hw⟩
  have hne : i ≠ j := by omega
  have hp : 0 < pull (m.X T) a i j :=
    response_pos hw ((le_abs_self _).trans_lt (hr.separate a hne))
  have he := ((m.law T ht).center a j).neg
  have hh := he.summable.le_tsum i (fun k _ => neg_nonneg.mpr (hr.pull_nonpos (hs k).1))
  rw [he.tsum_eq,pull_swap] at hh
  linarith only [hp,hh]

end Motion

end
end HeatKernel.FirstFoot
