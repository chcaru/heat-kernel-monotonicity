/-
A fixed, summable majorant for velocities times the moving odds.
-/
import FirstFoot.MixedCells

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {Y : Jets.Path m} {s t a K : ℝ}

theorem odds_control (hm : 0 < m) (ha : 0 < a) (hs : 2*a < s)
    (i : ℤ) (h : |Y.X s (i%m) - Y.X a (i%m)| ≤ K) (x : ℝ) :
    exp (2*a*|(↑(i/m):ℝ)|) * odds (Y.X s) x i ≤ exp K * odds (Y.X a) x i := by
  rw [odds,odds,positions Y (by linarith : 0 < s) i,positions Y ha i]
  by_cases hi : i ≤ 0
  · have hq : (↑(i/m) : ℝ) ≤ 0 := Int.cast_nonpos.mpr
      (Int.ediv_le_of_le_mul (by omega) (by simpa using hi))
    rw [if_pos hi,if_pos hi,← exp_add,← exp_add,exp_le_exp,abs_of_nonpos hq]
    linarith only [(abs_le.mp h).2,mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr hs.le)]
  have hq : 0 ≤ (↑(i/m) : ℝ) := by
    exact_mod_cast (Int.ediv_nonneg (by omega : 0 ≤ i) (by omega : (0:ℤ) ≤ m))
  rw [if_neg hi,if_neg hi,← exp_add,← exp_add,exp_le_exp,abs_of_nonneg hq]
  linarith only [(abs_le.mp h).1,mul_nonneg hq (sub_nonneg.mpr hs.le)]

theorem speed_control (ha : 0 < a) (hs : 0 < s) (hK : 0 ≤ K)
    (i : ℤ) (h : |Y.v s (i%m)| ≤ K) :
    |Y.v s i| ≤ (K+1/a)*exp (2*a*|(↑(i/m):ℝ)|) := by
  rw [speeds Y hs i]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),add_mul]
  have hp : 0 ≤ 2*a*|(↑(i/m):ℝ)| := by positivity
  apply add_le_add (h.trans (le_mul_of_one_le_right hK (one_le_exp hp)))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ ha]
  linarith only [add_one_le_exp (2*a*|(↑(i/m):ℝ)|)]

theorem Common.control (h : Common Y) (ht : 0 < t) (hm : 0 < m) (x : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ᶠ s in 𝓝 t, ∀ i, |Y.v s i| * odds (Y.X s) x i ≤ u i := by
  let a := t/4
  have ha : 0 < a := by unfold a; positivity
  have hat : 2*a < t := by unfold a; linarith
  obtain ⟨K,hK,hb⟩ := h.cells ht hm a
  refine ⟨_,((Y.tail ha) x).mul_left ((K+1/a)*exp K),?_⟩
  filter_upwards [hb,lt_mem_nhds hat] with s hs hsa
  intro i
  have hb := hs _ (mod_mem (k := i) hm)
  refine (mul_le_mul_of_nonneg_right
    (speed_control ha (by linarith : 0 < s) hK i hb.2) (odds_pos _ _ _).le).trans ?_
  rw [mul_assoc,mul_assoc _ (exp K)]
  exact mul_le_mul_of_nonneg_left (odds_control hm ha hsa i hb.1 x) (by positivity)

end Mixed

end
end HeatKernel.FirstFoot
