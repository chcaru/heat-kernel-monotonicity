/-
At the right boundary every reflected pair contributes in the same direction.
-/
import FirstFoot.RayOrder
import FirstFoot.Ordered

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {n : ℕ} {T t : ℝ} {X : ℤ → ℝ}

theorem right_max (m : Motion n) (ht : 0 < T) (i : ℤ) :
    m.X T (2-i) - m.X T 1 ≤ m.X T 1 - m.X T i := by
  have hn := m.degree
  have hr := m.row T ht
  have hf := m.folded (a := 2) (by decide) (by omega) ht
  have hp : pairCenter (m.X T) 2 i ≤ pairCenter (m.X T) 2 1 := by
    rw [← hr.center_mod 2 i]
    have ha := Int.emod_nonneg i (show (n:ℤ) ≠ 0 by omega)
    have hb := Int.emod_lt_of_pos i (show 0 < (n:ℤ) by omega)
    by_cases he : i%n = 0
    · rw [he,← center_reflect (m.X T) 2 0]
      exact hf.ordered (by omega) (by omega) (by omega)
    rw [← hr.center_min 2 (i%n)]
    exact hf.ordered (by omega) (by omega) (by omega)
  rw [pairCenter,pairCenter,show (2:ℤ)-1 = 1 by decide] at hp
  linarith only [hp]

theorem right_sum (h : Tails X) (ha : t ∈ Heights) :
    HasSum (fun i => atom t (X 1-X i) - atom t (X (2-i)-X 1))
      (2*(phase X (X 1) t - t/2)) := by
  have hs := h.terms (X 1) ha
  rw [show 2*(phase X (X 1) t - t/2) = phase X (X 1) t + phase X (X 1) t - t by ring]
  refine (((hs.add ((reverseLabel 2).hasSum_iff.mpr hs))).sub (hasSum_ite_eq (1:ℤ) t)).congr_fun
    fun i => ?_
  change _ = angleTerm X (X 1) t i + angleTerm X (X 1) t (2-i) - if i = 1 then t else 0
  rw [← neg_sub (X 1) (X (2-i))]
  unfold angleTerm
  split_ifs <;> first | omega | linarith only [Atom.refl ha (X 1-X (2-i))]

theorem right_side (m : Motion n) (ht : 0 < T) :
    WeakCost (fun t => phase (m.X T) (m.X T 1) t - t/2) := by
  have hu : Tails (m.X T) := fun x => (m.row T ht).summable_odds ht x
  constructor
  · intro t ha
    have hp := (right_sum hu ha).nonneg (fun i =>
      sub_nonneg.mpr ((Atom.strict ha).monotone (right_max m ht i)))
    linarith only [hp]
  intro s hs t ha hst
  have he := hasSum_le (fun i => normal_order hs ha hst (right_max m ht i))
    ((right_sum hu hs).div_const (sin s)) ((right_sum hu ha).div_const (sin t))
  rw [mul_div_assoc,mul_div_assoc] at he
  exact le_of_mul_le_mul_left he (by norm_num)

end RayCount

end
end HeatKernel.FirstFoot
