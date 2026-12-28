/-
Signs of the ordinary alternating heat sum, including affine walls.
-/
import ClassicalGroups.BridgeComparison

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open Lattice

def alternating (t : ℝ) (x : Vec n) := level 0 t x 0

theorem vanish (h : Alcove x) (hi : ¬ Inside x) (t : ℝ) :
    alternating t x = 0 := by
  unfold Inside at hi
  push Not at hi
  obtain ⟨i,j,hij,hf⟩ := hi
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x i - x j = k := by
    by_cases he : x i-x j = 0
    · exact ⟨0,by simpa using he⟩
    refine ⟨1,?_⟩
    have hm := h.2 i j hij
    simp only [Set.mem_Ioo,not_and] at hf
    have hh := hf (lt_of_le_of_ne hm.1 (Ne.symm he))
    rw [Int.cast_one]
    exact le_antisymm hm.2 (le_of_not_gt hh)
  let w : Fin n → ℤ := fun r => (if r = j then k else 0) - if r = i then k else 0
  have hw : ∑ i, w i = 0 := by simp [w,sum_sub_distrib]
  have he : x ∘ Equiv.swap i j = move x w := by
    ext r
    by_cases hu : r = i
    · subst r;simp [move,w,hij.ne];linarith
    by_cases hv : r = j
    · subst r;simp [move,w,hij.ne'];linarith
    simp [move,w,hu,hv,Equiv.swap_apply_of_ne_of_ne hu hv]
  have hh := permute_level 0 t x (Equiv.swap i j) 0
  rw [he,show (0 : Orders n) ∘ Equiv.swap i j = 0 from rfl,
    level_move _ _ _ w hw,Equiv.Perm.sign_swap hij.ne] at hh
  norm_num at hh
  unfold alternating
  linarith

theorem normal_pos (h : Inside x) : 0 < normal x := by
  apply mul_pos (prod_pos (fun i _ => by positivity))
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  by_cases hi : i < j
  · have hh := h i j hi
    have hp := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hh.1)
      (by nlinarith [pi_pos,hh.2])
    rw [if_pos hi,Lattice.factor,if_neg (show ¬wall (x i-x j) from hp.ne')]
    exact hp
  rw [if_neg hi];exact one_pos

theorem orders_zero (h : Inside x) : orders x = 0 := by
  ext i
  refine sum_eq_zero fun j _ => if_neg fun hh => ?_
  have he := h i j hh.1
  exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos he.1) (by nlinarith [pi_pos,he.2])).ne' hh.2

def value (b : Fin n) (T : ℝ) (x : Vec n) :=
  Weyl.density (π^2/T) (Weyl.groupPoint b x)

theorem regular (b : Fin n) (h : Alcove x) (hi : Inside x) (ht : 0 < T) :
    alternating T x = normal x * (Turns.scale n T * value b T x) := by
  have he := Weyl.density_chart b (ShortTime.flip_pos ht) x
  rw [Weyl.chart_fixed b h.1,Weyl.poisson (Fin.pos b) ht h.1,Complex.ofReal_inj,
    wrap,orders_zero hi] at he
  rw [value,he,mul_div_cancel₀ _ (Turns.scale_pos (Fin.pos b) ht).ne',
    mul_div_cancel₀ _ (normal_ne x)]
  rfl

theorem alternating_nn (hn : 0 < n) (h : Alcove x) (ht : 0 < T) :
    0 ≤ alternating T x := by
  by_cases hi : Inside x
  · rw [regular ⟨0,hn⟩ h hi ht]
    exact (mul_pos (normal_pos hi) (mul_pos (Turns.scale_pos hn ht)
      (MatrixHeat.density_pos hn (ShortTime.flip_pos ht) _))).le
  rw [vanish h hi]
end
end HeatKernel.FirstFoot.Bridge
