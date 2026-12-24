/-
All leading rows are single modes except the first, where the two extreme frequencies tie.
-/
import FirstFoot.DualDominate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ}

theorem keep_self (i : Fin n) (r : ℕ) (y v : ℝ) :
    keep i r y v i.val = character n r y v i.val := by
  simp [keep,cardinal_eval]

theorem keep_end (i : Fin n) (r : ℕ) (y v : ℝ) :
    keep i r y v n = if i.val = 0 then cardinal i n * character n r y v n else 0 := by
  have hn : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have he : (freq n i.val)^2 = (freq n n)^2 ↔ i.val = 0 := by
    simp only [freq,Int.cast_natCast]
    constructor
    · intro h
      by_contra hi
      have hh : (0:ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero hi
      nlinarith [mul_pos hh (sub_pos.mpr hn)]
    intro h
    rw [h,Nat.cast_zero]
    ring
  simp only [keep,he]

theorem keep_sum (i : Fin n) (r : ℕ) (y v : ℝ) :
    ∑' l, keep i r y v l = character n r y v i.val +
      if i.val = 0 then cardinal i n * character n r y v n else 0 := by
  rw [tsum_eq_sum (s := {(i.val:ℤ),(n:ℤ)})]
  · rw [sum_insert (by simp; omega),sum_singleton,keep_self,keep_end]
  intro l hl
  simp only [mem_insert,mem_singleton] at hl
  rcases gap i l with h|h|h|h
  · simp [keep,h]
  · exact (hl (.inl h)).elim
  · exact (hl (.inr h.1)).elim
  exact if_neg h.ne

def lead (a : Sites n) (v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => character n (a.r j) (a.y j) v i.val +
    if i.val = 0 then cardinal i n * character n (a.r j) (a.y j) v n else 0

theorem normalized_limit (a : Sites n) (v : ℝ) (i j : Fin n) :
    Tendsto (fun t => normalized a t v i j) (𝓝[>] (0:ℝ)) (𝓝 (lead a v i j)) := by
  have hh := sum_limit i (a.r j) (a.y j) v
  rw [keep_sum] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (normalized_apply a ht v i j).symm

theorem det_limit (a : Sites n) (v : ℝ) :
    Tendsto (fun t => (normalized a t v).det) (𝓝[>] (0:ℝ)) (𝓝 (lead a v).det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum univ fun σ _ => Tendsto.const_mul _
    (tendsto_finsetProd univ fun i _ => normalized_limit a v (σ i) i)

end DualHeat

end
end HeatKernel.FirstFoot
