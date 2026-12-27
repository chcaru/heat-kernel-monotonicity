/-
At a tilt v(t) → 1 only lifts zero and one remain in the common row, and only zero at an interior turn.
-/
import FirstFoot.SliceCut
import FirstFoot.EndPivot

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {v : ℝ → ℝ} {y : ℝ}

def weight (σ : ℕ) (v : ℝ → ℝ) (t : ℝ) := exp (-t*(1-v t))*wave σ 1

theorem common_two (σ k : ℕ) (hv : Tendsto v atTop (𝓝 1)) :
    Fast (fun t => moment σ k 0 t (v t*t) - (pivot 0 k + weight σ v t)) 0 := by
  have hu := hv.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 3/2))
  have hh : Fast (fun t => exp (t*cost (v t) 0)*moment σ k 0 t (v t*t) -
      (pivot 0 k + weight σ v t)) 0 := by
    refine uniform_cut σ k (δ := 1) one_pos hu
      (fun t => (hasSum_ite_eq (0:ℤ) (pivot 0 k)).add (hasSum_ite_eq (1:ℤ) (weight σ v t))) ?_
    intro t j
    by_cases h0 : j = 0
    · left; subst j; simp [scaled_expr,pivot,wave,zero_pow_eq]
    by_cases h1 : j = 1
    · left; subst j; simp [scaled_expr,cost,weight,mul_comm]
    right
    refine ⟨by simp [h0,h1],fun a ha => ?_⟩
    simp only [cost,add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    by_cases hp : 0 < j
    · have hj : (2:ℝ) ≤ j := by exact_mod_cast (show (2:ℤ) ≤ j by omega)
      nlinarith only [hj,ha.2,mul_nonneg (sub_nonneg.mpr hj)
        (sub_nonneg.mpr (show a ≤ j by linarith only [hj,ha.2]))]
    have hj : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith only [hj,ha.1]
  simpa [cost] using hh

theorem marked_one (σ k : ℕ) (hv : Tendsto v atTop (𝓝 1)) (hy : 0 < y) (hu : y < 1) :
    Fast (fun t => exp (t*cost (v t) y)*moment σ k y t (v t*t)) (y^k) := by
  let d := min y (1-y)
  have hd : 0 < d := lt_min hy (sub_pos.mpr hu)
  have hv' := hv.eventually (Icc_mem_nhds (sub_lt_self (1:ℝ) hd) (lt_add_of_pos_right _ hd))
  have hh : Fast (fun t => exp (t*cost (v t) y)*moment σ k y t (v t*t)-y^k) 0 := by
    refine uniform_cut σ k hd hv' (fun _ => hasSum_ite_eq (0:ℤ) (y^k)) ?_
    intro t j
    by_cases h0 : j = 0
    · left; subst j; simp [scaled_expr,wave]
    refine Or.inr ⟨if_neg h0,fun a ha => ?_⟩
    have hs : |a-2*y| ≤ 1-d := abs_le.mpr ⟨by linarith only [ha.1,show d ≤ 1-y from min_le_right _ _],
      by linarith only [ha.2,show d ≤ y from min_le_left _ _]⟩
    have hg := separation (l := 0) (v := a) (y := y) (by simpa using hs.trans_lt (sub_lt_self _ hd)) h0
    simp only [Int.cast_zero,zero_add,Terminal.gap] at hg
    linarith only [hg,hs]
  intro p
  simpa only [sub_zero] using hh p

end SliceLimit

end
end HeatKernel.FirstFoot
