/-
Pairwise products are periodic even for an antiperiodic function.
-/
import FirstFoot.ParaFrame

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {g : ℝ → ℝ} {u : Fin n → ℝ}

def Paired (g : ℝ → ℝ) := ∀ x y, g (x+2) * g (y+2) = g x * g y

theorem Paired.shift (h : Paired g) (x y : ℝ) (k : ℤ) :
    g (x+k*2)*g (y+k*2) = g x*g y := by
  have he : Function.Periodic (fun z => g (x+z)*g (y+z)) 2 :=
    fun z => by simpa only [add_assoc] using h (x+z) (y+z)
  simpa only [zero_add,add_zero] using (he.int_mul k 0)

theorem Paired.strict (h : Paired g) (hw : Weak g u) (hp : 0 < score g u) :
    Frame g u := by
  have hn (i : Fin n) : g (u i) ≠ 0 :=
    fun he => (prod_ne_zero_iff.mp hp.ne' i (mem_univ i)) (by simp [he])
  have hz (j : ℕ) : g (point u j) ≠ 0 := by
    unfold point
    split_ifs
    · exact hn _
    intro he
    have hh := h (u 0) (u 0)
    rw [he,zero_mul] at hh
    exact mul_ne_zero (hn 0) (hn 0) hh.symm
  intro j hj
  have hl := lt_of_le_of_ne (hw j hj).2 (mul_ne_zero (hz _) (hz _))
  refine ⟨lt_of_le_of_ne (hw j hj).1 ?_,hl⟩
  intro he
  rw [he,← sq] at hl
  exact (sq_nonneg _).not_gt hl

theorem Paired.fit (h : Paired g) (hf : Frame g u) :
    ∃ w : Fin n → ℝ, w ∈ Set.Icc 0 (fun _ => 4) ∧ Frame g w ∧ score g w = score g u := by
  let k : ℤ := -⌊u 0 / 2⌋
  let w (i : Fin n) := u i + k*2
  have hl : 0 ≤ w 0 ∧ w 0 ≤ 2 := by
    unfold w k
    rw [Int.cast_neg]
    constructor <;> linarith [Int.floor_le (u 0 / 2), Int.lt_floor_add_one (u 0 / 2)]
  have he (i : ℕ) : point w i = point u i + k*2 := by
    unfold point w
    split_ifs <;> ring
  refine ⟨w,⟨?_,?_⟩,?_,?_⟩
  · intro i
    exact hl.1.trans (add_le_add_left (hf.weak.bounds i).1 _)
  · intro i
    have hx := (hf.weak.bounds i).2
    unfold w at hl ⊢
    linarith
  · intro j hj
    rw [he,he,h.shift,add_lt_add_iff_right]
    exact hf j hj
  exact prod_congr rfl fun i _ => by unfold w; rw [sq,sq,h.shift]

end Parabolic

end
end HeatKernel.FirstFoot
