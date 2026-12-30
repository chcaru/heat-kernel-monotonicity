/-
Multiply a C¹ expansion by time or by a smooth function of the tangential variable.
-/
import PolarHeat.FaceAlgebra

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open Riemann

variable {a b c u s t C M L T : ℝ} {p q : ℝ → ℝ}

variable {f g : ℝ → ℝ → ℝ}

variable {p' q' : ℝ → ℝ}

lemma time_remainder {a b c t C M : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < C)
    (h : |a-b-t*c| ≤ C*t^2) (h' : |c| ≤ M) :
    |t*a-t*b| ≤ (C+M)*t^2 := by
  rw [← mul_sub,abs_mul,abs_of_pos ht,show (C+M)*t^2 = t*(C*t+M*t) by ring]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have he := abs_sub_abs_le_abs_sub (a-b) (t*c)
  rw [abs_mul,abs_of_pos ht] at he
  nlinarith [mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith) hc.le]

lemma Expansion.time (h : Expansion f p q) :
    Expansion (fun t s => t * f t s) (fun _ => 0) p := by
  obtain ⟨hp,hq,C,hC,hf⟩ := h
  obtain ⟨M,hM,hm⟩ := regular_bounds hq
  refine ⟨contDiffAt_const,hp,C+M,add_pos hC hM,?_⟩
  filter_upwards [hf,hm,atStart_pos,tendsto_fst.eventually
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))] with z hf hm ht ht'
  rw [deriv_const,deriv_const_mul _ (hf.1.differentiableAt one_ne_zero),sub_zero,sub_zero]
  exact ⟨contDiffAt_const.mul hf.1,time_remainder ht ht' hC hf.2.1 hm.1,
    time_remainder ht ht' hC hf.2.2 hm.2⟩

lemma Expansion.mul_left (h : Expansion f p q) (ha : ContDiffAt ℝ ∞ p' 0) :
    Expansion (fun t s => p' s * f t s) (fun s => p' s * p s) (fun s => p' s * q s) := by
  obtain ⟨hp,hq,C,hC,hf⟩ := h
  obtain ⟨M,hM,hm⟩ := regular_bounds ha
  refine ⟨ha.mul hp,ha.mul hq,2*M*C,by positivity,?_⟩
  filter_upwards [hf,hm,regular_near ha,regular_near hp,regular_near hq]
    with z hf hm ha hp hq
  have ht := ha.differentiableAt one_ne_zero
  rw [deriv_fun_mul ht (hf.1.differentiableAt one_ne_zero),
    deriv_fun_mul ht (hp.differentiableAt one_ne_zero),
    deriv_fun_mul ht (hq.differentiableAt one_ne_zero)]
  have bound {a b : ℝ} (hx : |a| ≤ M) (hy : |b| ≤ C*z.1^2) :
      |a*b| ≤ M*C*z.1^2 := by
    rw [abs_mul,mul_assoc]
    gcongr
  refine ⟨ha.mul hf.1,?_,?_⟩
  · rw [← mul_sub,mul_left_comm z.1,← mul_sub]
    exact (bound hm.1 hf.2.1).trans (by nlinarith [show 0 ≤ M*C*z.1^2 by positivity])
  have he := (abs_add_le ..).trans (add_le_add (bound hm.2 hf.2.1) (bound hm.1 hf.2.2))
  convert! he using 1
  · congr 1
    ring
  ring

lemma Expansion.const_mul (h : Expansion f p q) (c : ℝ) :
    Expansion (fun t s => c * f t s) (fun s => c * p s) (fun s => c * q s) :=
  h.mul_left contDiffAt_const
end
end PolarHeat.Stratum
