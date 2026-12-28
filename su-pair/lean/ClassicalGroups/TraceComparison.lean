/-
Two-sided, time-dependent comparison with trace on the entire closed triangle.
-/
import ClassicalGroups.TraceDistance

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

theorem lipschitz (ht : 0 < t) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y a b, x ∈ Set.Icc 0 π → y ∈ Set.Icc 0 (π/3) →
      a ∈ Set.Icc 0 π → b ∈ Set.Icc 0 (π/3) →
      |dx heat t x y - dx heat t a b| ≤ K * max |x-a| |y-b| ∧
      |dy heat t x y - dy heat t a b| ≤ K * max |x-a| |y-b| := by
  let f : Angles → Angles := fun p => (dx heat t p.1 p.2,dy heat t p.1 p.2)
  have hd : ContDiff ℝ 1 (fun p : Angles => (t,p)) := by fun_prop
  have h : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨h1,h2⟩ := grad_reg (t,p) ht
    exact (h1.prodMk h2).comp p hd.contDiffAt
  obtain ⟨K,hK⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc (0:ℝ) π).prod (convex_Icc 0 (π/3))) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K+1,by positivity,fun u v r s hu hv hr hs => ?_⟩
  have hh := (hK.dist_le_mul (u,v) ⟨hu,hv⟩ (r,s) ⟨hr,hs⟩).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  simpa only [f,Prod.dist_eq,Real.dist_eq,max_le_iff] using hh

theorem upper (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, cell true x y →
      -dx heat t x y ≤ C*g x y ∧ -dy heat t x y ≤ C*k x y := by
  obtain ⟨K,hK,h⟩ := lipschitz ht
  refine ⟨3*K*π,by positivity,fun x y hc => ?_⟩
  have hx : x ∈ Set.Icc 0 π := ⟨cell_x hc,hc.2.2.1⟩
  have hy : y ∈ Set.Icc 0 (π/3) := ⟨hc.1,cell_y hc⟩
  have hp : 0 < π/3 := by positivity
  have hg := near_g hc
  have hk := near_k hc
  constructor
  · have hu := (h x y 0 y hx hy (Set.left_mem_Icc.mpr pi_pos.le) hy).1
    have hv := (h x y π y hx hy (Set.right_mem_Icc.mpr pi_pos.le) hy).1
    rw [dx_zero ht,sub_zero,sub_zero,sub_self,abs_zero,abs_of_nonneg hx.1,max_eq_left hx.1] at hu
    have h0 : x-π ≤ 0 := sub_nonpos.mpr hx.2
    rw [dx_pi ht,sub_zero,sub_self,abs_zero,abs_of_nonpos h0,neg_sub,
      max_eq_left (sub_nonneg.mpr hx.2)] at hv
    apply (neg_le_abs _).trans
    have hw := le_min hu hv
    rw [← mul_min_of_nonneg _ _ hK.le] at hw
    have hg0 := (g_control hc).1
    exact hw.trans ((mul_le_mul_of_nonneg_left hg hK.le).trans (by
      nlinarith [show 0 ≤ K * π * g x y by positivity]))
  · have hu := (h x y x 0 hx hy hx (Set.left_mem_Icc.mpr hp.le)).2
    have hv := (h x y π (π/3) hx hy (Set.right_mem_Icc.mpr pi_pos.le)
      (Set.right_mem_Icc.mpr hp.le)).2
    rw [dy_zero ht,sub_zero,sub_zero,sub_self,abs_zero,abs_of_nonneg hy.1,max_eq_right hy.1] at hu
    rw [far ht,sub_zero,abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr hy.2)] at hv
    have h2 := hv.trans (mul_le_mul_of_nonneg_left
      (show max (-(x-π)) (-(y-π/3)) ≤ 3*(π/3-y) by
        rw [max_le_iff]; constructor <;> linarith [hc.2.1,hy.2]) hK.le)
    apply (neg_le_abs _).trans
    have h3 : |dy heat t x y| ≤ 3*K*min y (π/3-y) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min (hu.trans (by nlinarith [hy.1])) (h2.trans_eq (by ring))
    exact h3.trans ((mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 3*K)).trans_eq
      (by ring))

theorem trace_bounds (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x y, cell true x y →
      (c*g x y ≤ -dx heat t x y ∧ -dx heat t x y ≤ C*g x y) ∧
      (c*k x y ≤ -dy heat t x y ∧ -dy heat t x y ≤ C*k x y) := by
  obtain ⟨C,_,h⟩ := upper ht
  obtain ⟨c,hc,l⟩ := strict_closed ht
  refine ⟨c,max c C,hc,le_max_left _ _,fun x y hxy =>
    ⟨⟨(l _ _ hxy).1,(h _ _ hxy).1.trans ?_⟩,⟨(l _ _ hxy).2,(h _ _ hxy).2.trans ?_⟩⟩⟩
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (g_control hxy).1
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (k_control hxy).1
end
end HeatKernel.FirstFoot.Triangle
