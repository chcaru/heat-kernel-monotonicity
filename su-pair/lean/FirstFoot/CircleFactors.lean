/-
Two factors in the descent for consecutive secants. Both are controlled
by pairing the images to the left and right of the central one.
-/
import FirstFoot.CircleSquare

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def sechPair (d x : ℝ) := k 0 (x+d)+k 0 (x-d)

theorem sech_closed (d x : ℝ) :
    sechPair d x = 2*cosh d*cosh x/(cosh d^2-1+cosh x^2) := by
  have he : cosh (x+d)*cosh (x-d) = cosh d^2-1+cosh x^2 := by
    rw [cosh_add, cosh_sub]
    linear_combination -(sinh d)^2*(sinh_sq x) - (cosh x^2-1)*(sinh_sq d)
  simp only [sechPair,k, add_zero]
  rw [div_add_div _ _ (cosh_pos _).ne' (cosh_pos _).ne', he, cosh_add, cosh_sub]
  ring

theorem adjusted_closed (d x : ℝ) :
    (sechPair d x+2*k 0 d)/(k 0 x+1) =
      2/cosh d*(1+(cosh x-1)*(cosh d^2-1)/(cosh d^2-1+cosh x^2)) := by
  have ha := cosh_pos d
  have hu := cosh_pos x
  have hb : 0 < cosh d^2-1+cosh x^2 := by rw [← sinh_sq]; positivity
  simp only [sech_closed, k, add_zero]
  field_simp
  ring

variable {x y T d : ℝ}

theorem sech_ratios (hx : 0 ≤ x) (hxy : x ≤ y) (hd : y ≤ d) :
    sechPair d x/k 0 x ≤ sechPair d y/k 0 y ∧
    (sechPair d x+2*k 0 d)/(k 0 x+1) ≤ (sechPair d y+2*k 0 d)/(k 0 y+1) := by
  have hy := hx.trans hxy
  have h : cosh x ≤ cosh y := cosh_le_cosh.mpr (by simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hxy)
  have h' : cosh y ≤ cosh d :=
    cosh_le_cosh.mpr (by simpa [abs_of_nonneg hy, abs_of_nonneg (hy.trans hd)] using hd)
  have ha := cosh_pos d
  have hb : 0 ≤ cosh d^2-1 := by rw [← sinh_sq]; positivity
  have hu := cosh_pos x
  have hv := cosh_pos y
  have hx0 : 0 < cosh d^2-1+cosh x^2 := by positivity
  have hy0 : 0 < cosh d^2-1+cosh y^2 := by positivity
  constructor
  · simp only [sech_closed,k,add_zero]
    field_simp
    linarith only [mul_nonneg hb
      (sub_nonneg.mpr (pow_le_pow_left₀ hu.le h 2))]
  · rw [adjusted_closed, adjusted_closed]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ hx0 hy0]
    have ht : (cosh x-1)*(cosh y-1) ≤ cosh d^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr (one_le_cosh _)) ha.le
    linarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr h)) (sub_nonneg.mpr ht)]

theorem ratios (ht : 0 < T) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    K T 0 x/k 0 x ≤ K T 0 y/k 0 y ∧
    (K T 0 x+K T 0 0)/(k 0 x+1) ≤ (K T 0 y+K T 0 0)/(k 0 y+1) := by
  have h (j : ℕ) := sech_ratios hx hxy (hy.trans ((show T ≤ 2*T by linarith).trans
    (step_ge ht j)))
  have hs (z : ℝ) : HasSum (fun j => sechPair (step T j) z) (K T 0 z-k 0 z) :=
    pair_K at_zero ht z
  have hs0 : HasSum (fun j => 2*k 0 (step T j)) (K T 0 0-1) := by
    simpa [sechPair, two_mul, show k 0 0 = 1 by simp [k]] using hs 0
  constructor
  · have he := hasSum_le (fun j => (h j).1) ((hs x).div_const _) ((hs y).div_const _)
    rw [sub_div, sub_div, div_self (at_zero.pos x).ne', div_self (at_zero.pos y).ne'] at he
    linarith
  · have he := hasSum_le (fun j => (h j).2) (((hs x).add hs0).div_const _)
      (((hs y).add hs0).div_const _)
    have heq (z : ℝ) : (K T 0 z - k 0 z + (K T 0 0 - 1))/(k 0 z+1) =
        (K T 0 z+K T 0 0)/(k 0 z+1)-1 := by
      have := at_zero.pos z
      field_simp
      ring
    rw [heq, heq] at he
    linarith

theorem factor_mono (ht : 0 < T) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    (k 0 y+1)/(K T 0 y+K T 0 0) ≤ (k 0 x+1)/(K T 0 x+K T 0 0) := by
  have hs := (ratios ht hx hxy hy).2
  have h0 := at_zero.Kpos ht 0
  have h1 := at_zero.Kpos ht x
  have h2 := at_zero.Kpos ht y
  have hx' := at_zero.pos x
  have hy' := at_zero.pos y
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hs ⊢
  linarith only [hs]

theorem adjacent_factor (ht : 0 < T) {z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyz : y ≤ z) (hz : z ≤ T) :
    (k 0 y+k 0 z)/(K T 0 y+K T 0 z) ≤ (k 0 x+k 0 y)/(K T 0 x+K T 0 y) := by
  have h0 := at_zero.Kpos ht x
  have h1 := at_zero.Kpos ht y
  have h2 := at_zero.Kpos ht z
  have hs := (ratios ht hx hxy (hyz.trans hz)).1
  have hq := (ratios ht (hx.trans hxy) hyz hz).1
  rw [div_le_div_iff₀ (at_zero.pos _) (at_zero.pos _)] at hs hq
  apply le_trans (b := k 0 y/K T 0 y)
  · rw [div_le_div_iff₀ (by positivity) h1]
    linarith only [hq]
  · rw [div_le_div_iff₀ h1 (by positivity)]
    linarith only [hs]

end
end HeatKernel.FirstFoot.Circle
