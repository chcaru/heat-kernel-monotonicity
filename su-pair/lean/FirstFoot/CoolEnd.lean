/-
Pass the oscillation estimate to arbitrary terminal slope vectors.
-/
import FirstFoot.CoolData

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

theorem ct_eq (t : ℝ) : ct t = (1+exp (-t))/(1-exp (-t)) := by
  have he : exp (-t) = exp (-(t/2))/exp (t/2) := by
    rw [← exp_sub,show -(t/2)-t/2 = -t by ring]
  have hp := exp_pos (t/2)
  rw [he,ct,cosh_eq,sinh_eq,div_div_div_cancel_right₀ two_ne_zero,
    ← div_self hp.ne',← add_div,← sub_div,div_div_div_cancel_right₀ hp.ne']

theorem ct_limit : Tendsto ct atTop (𝓝 1) := by
  have ht : Tendsto (fun t => exp (-t)) atTop (𝓝 0) := by
    simpa only [exp_neg,Pi.inv_def] using tendsto_exp_atTop.inv_tendsto_atTop
  have h := (ht.const_add 1).div (ht.const_sub 1) (by norm_num)
  simp only [add_zero,sub_zero,div_one] at h
  exact h.congr (fun x => (ct_eq x).symm)

variable {n : ℕ} {X Y : Trajectory n} {u v : ℤ → ℝ} {C T : ℝ}

def End (A : Trajectory n) (u : ℤ → ℝ) :=
  ∀ i ∈ range n, Tendsto (fun s => A.X s i/s) atTop (𝓝 (u i))

theorem End.span_limit (hx : End X u) (hy : End Y v)
    {a : ℕ × ℕ} (ha : a ∈ pairs n) :
    Tendsto (fun t => span (X.X t) (Y.X t) a/t) atTop (𝓝 (span u v a)) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨hi,hj⟩ := mem_product.mp ha
  simpa only [span,diff,sub_div] using ((hx i hi).sub (hy i hi)).sub ((hx j hj).sub (hy j hj))

theorem End.contraction (hx : End X u) (hy : End Y v)
    (hc : 0 ≤ C) (he : ∀ a ∈ pairs n, span u v a ≤ C)
    {a : ℕ × ℕ} (ha : a ∈ pairs n) (ht : 0 < T) :
    span (X.X T) (Y.X T) a/T ≤ C*exp (-2*q n*(ct T-1)) := by
  have hle (b : ℝ) (hb : C < b) :
      span (X.X T) (Y.X T) a/T ≤ b*exp (-2*q n*(ct T-1)) := by
    have hh : ∀ᶠ s in atTop, ∀ j ∈ pairs n, span (X.X s) (Y.X s) j/s ≤ b :=
      (pairs n).eventually_all.mpr fun j hj =>
        ((hx.span_limit hy hj).eventually (eventually_lt_nhds ((he j hj).trans_lt hb))).mono
          fun _ hk => hk.le
    refine ge_of_tendsto (((continuous_exp.tendsto _).comp
      ((ct_limit.const_sub (ct T)).const_mul (-2*q n))).const_mul b) ?_
    filter_upwards [hh,eventually_ge_atTop T] with s hs hl
    exact Cooling.contraction X Y (ht.trans_le hl) (hc.trans hb.le) hs _ ha ht hl
  apply le_of_forall_pos_lt_add
  intro ε hε
  let z := exp (-2*q n*(ct T-1))
  have hz : 0 < z := exp_pos _
  have hu := hle (C+ε/(2*z)) (lt_add_of_pos_right _ (by positivity))
  have hh : ε/(2*z)*z = ε/2 := by field_simp
  change _ ≤ _*z at hu
  change _ < C*z+ε
  linarith only [hu,hh,hε]

end Cooling

end
end HeatKernel.FirstFoot
