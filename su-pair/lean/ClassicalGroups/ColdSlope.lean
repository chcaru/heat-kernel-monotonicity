/-
Exact radial factorization along the small-time family.
-/
import ClassicalGroups.ColdQuotient

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

theorem energy_deriv (m : ℕ) (D : ℝ) :
    HasDerivAt (energy m) (2/↑(m+1:ℕ)*(m*D-1)) D := by
  have h := ((hasDerivAt_id' D).const_mul ((2:ℝ)/↑(m+1:ℕ))).const_sub ((1:ℝ)-1/↑(m+1:ℕ))
  have hd := h.fun_add (((hasDerivAt_id' D).fun_pow 2).const_mul ((1:ℝ)-1/↑(m+1:ℕ)))
  refine hd.congr_deriv ?_
  norm_num
  field_simp
  ring

theorem energy_rate (hm : 0 < m) (ht : 0 < T) (c : ℝ) :
    HasDerivAt (fun x => -T*energy m x) (2*m*c) (offset m c T) := by
  refine ((energy_deriv _ _).const_mul _).congr_deriv ?_
  rw [displacement hm,distanceFactor,foot]
  field_simp
  ring

theorem radial_eq (w : Bounds p T R A) (hd : offset (p+1) c T ∈ Metric.ball (foot (p+1)) R)
    (hv : 0 < totalB p T (offset (p+1) c T)) :
    let D := offset (p+1) c T
    0 < K (p+1) T D ∧
      Layer.radial (p+1) T D/K (p+1) T D =
      -(distanceFactor (p+1) c/T)*(2*↑(p+1:ℕ)*c+deriv (totalB p T) D/totalB p T D) := by
  intro D
  have ht := w.positive
  have hc := constant_pos p ht
  have he : K (p+1) T =ᶠ[𝓝 D] fun x =>
      constant p T*exp (-T*energy (p+1) x)*T^p*totalB p T x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hd] with x hx
    exact factor p ht (w.nozero _ hx)
  have hr := (((energy_rate (Nat.succ_pos p) ht c).exp.const_mul (constant p T)).mul_const
    (T^p)).fun_mul (total_deriv w hd).differentiableAt.hasDerivAt
  have hx : D-1/↑(p+1:ℕ) = -(distanceFactor (p+1) c/T) := by
    unfold D
    rw [displacement (Nat.succ_pos p),foot]
    ring
  change 0 < totalB p T D at hv
  rw [Layer.radial,hx,he.eq_of_nhds,(hr.congr_of_eventuallyEq he).deriv]
  change 0 < _ ∧ -(distanceFactor (p+1) c/T)*
    (constant p T * (exp (-T*energy (p+1) D)*(2*↑(p+1:ℕ)*c))*T^p*totalB p T D+
    constant p T * exp (-T*energy (p+1) D)*T^p*deriv (totalB p T) D)/_ = _
  constructor
  · positivity
  field_simp
end
end HeatKernel.FirstFoot.Cold
