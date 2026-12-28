/-
Strict trace lower bounds on the closed triangle, with equality sets for both partials.
-/
import ClassicalGroups.StrictInterior

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem extend {f : Angles → ℝ} (hc : Continuous f)
    (h : ∀ u v, inside u v → 0 ≤ v → 0 ≤ f (u,v)) (hx : cell true x y) :
    0 ≤ f (x,y) := by
  let w := fun r : ℝ => ((1-r)*x + r*(π/2), (1-r)*y)
  have hh : Continuous (fun r => f (w r)) := hc.comp (by unfold w; fun_prop)
  have hw : w 0 = (x,y) := by simp [w]
  rw [← hw]
  apply ge_of_tendsto (hh.continuousAt.continuousWithinAt (s := Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with r hr h1
  change 0 < r at hr
  change r < 1 at h1
  have hy := mul_nonneg (sub_nonneg.mpr h1.le) hx.1
  apply h _ _ _ hy
  unfold inside
  rw [abs_of_nonneg hy]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.1 (sub_nonneg.mpr h1.le),pi_pos]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 (sub_nonneg.mpr h1.le),pi_pos]

theorem continuous_grads (ht : 0 < t) :
    Continuous (fun p : Angles => dx heat t p.1 p.2) ∧
    Continuous (fun p : Angles => dy heat t p.1 p.2) := by
  have h : Continuous (fun p : Angles => (t,p)) := by fun_prop
  constructor <;> rw [continuous_iff_continuousAt] <;> intro p
  · exact (grad_reg (t,p) ht).1.continuousAt.comp h.continuousAt
  · exact (grad_reg (t,p) ht).2.continuousAt.comp h.continuousAt

theorem strict_closed (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, cell true x y →
      c*g x y ≤ -dx heat t x y ∧ c*k x y ≤ -dy heat t x y := by
  obtain ⟨c,hc,h⟩ := strict_open ht
  refine ⟨c,hc,fun x y hx => ?_⟩
  have h1 := (continuous_grads ht).1
  have h2 := (continuous_grads ht).2
  constructor
  · have h3 : Continuous (fun p : Angles => c*g p.1 p.2) := by unfold g; fun_prop
    have h4 : Continuous (fun p : Angles => -dx heat t p.1 p.2 - c*g p.1 p.2) := h1.neg.sub h3
    apply sub_nonneg.mp
    apply extend h4 _ hx
    intro u v hi hv
    exact sub_nonneg.mpr (h u v hi hv).1
  · have h3 : Continuous (fun p : Angles => c*k p.1 p.2) := by unfold k; fun_prop
    have h4 : Continuous (fun p : Angles => -dy heat t p.1 p.2 - c*k p.1 p.2) := h2.neg.sub h3
    apply sub_nonneg.mp
    apply extend h4 _ hx
    intro u v hi hv
    exact sub_nonneg.mpr (h u v hi hv).2

theorem dx_neg (ht : 0 < t) (hc : cell true x y) (h : 0 < x) (h' : x < π) :
    dx heat t x y < 0 := by
  obtain ⟨c,hc',h0⟩ := strict_closed ht
  exact neg_pos.mp ((mul_pos hc' (g_pos hc h h')).trans_le (h0 x y hc).1)

theorem dy_neg (ht : 0 < t) (hc : cell true x y) (h : 0 < y) (h' : y < π/3) :
    dy heat t x y < 0 := by
  obtain ⟨c,hc',h0⟩ := strict_closed ht
  exact neg_pos.mp ((mul_pos hc' (k_pos hc h h')).trans_le (h0 x y hc).2)
end
end HeatKernel.FirstFoot.Triangle
