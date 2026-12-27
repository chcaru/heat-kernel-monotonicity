/-
Normalize at coefficient zero in a neighborhood where the denominator is nonzero.
-/
import FirstFoot.GaussLocal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

namespace Series

variable (A : Series) (y : ℝ)

def normal (h : ℝ) : Coeff := (A.f (y+h) 0)⁻¹ • A.f (y+h)

def gradient (h : ℝ) : Coeff :=
  (-A.d (y+h) 0 / A.f (y+h) 0 ^ 2) • A.f (y+h) +
    (A.f (y+h) 0)⁻¹ • A.d (y+h)

theorem shifted (j : ℤ) (h : ℝ) :
    HasDerivAt (fun v => A.f (y+v) j) (A.d (y+h) j) h := by
  simpa only [Function.comp_def,mul_one] using
    (A.deriv j (y+h)).comp h ((hasDerivAt_id' h).const_add y)

theorem normal_deriv (j : ℤ) {h : ℝ} (hn : A.f (y+h) 0 ≠ 0) :
    HasDerivAt (fun v => A.normal y v j) (A.gradient y h j) h :=
  ((A.shifted y 0 h).inv hn).fun_mul (A.shifted y _ _)

theorem local_control (hn : A.f y 0 ≠ 0) :
    ∃ S : Set ℝ, IsOpen S ∧ IsPreconnected S ∧ 0 ∈ S ∧
      (∀ h ∈ S, A.f (y+h) 0 ≠ 0) ∧ LocalBound S (A.gradient y) := by
  let C := ‖(A.f (y+0) 0)⁻¹‖ + 1
  have he : A.f (y+0) 0 ≠ 0 := by simpa using hn
  have hc := (A.shifted y 0 0).continuousAt
  have hb : ∀ᶠ h in 𝓝 (0:ℝ), ‖(A.f (y+h) 0)⁻¹‖ < C :=
    ((A.shifted y 0 0).inv he).continuousAt.norm (gt_mem_nhds (lt_add_one _))
  have hh : ∀ᶠ h in 𝓝 (0:ℝ), |h| < 1 :=
    continuousAt_id.abs (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp
    ((hc.eventually_ne he).and (hb.and hh))
  let S := Metric.ball (0:ℝ) δ
  have hr (h : ℝ) (hS : h ∈ S) : |h| ≤ 1 := (hs hS).2.2.le
  have hu (h : ℝ) (hS : h ∈ S) : ‖(A.f (y+h) 0)⁻¹‖ ≤ C := (hs hS).2.1.le
  refine ⟨S,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self hδ,
    fun _ hS => (hs hS).1,?_⟩
  obtain ⟨u,_,hb'⟩ := A.bound_d.uniform (|y|+1)
  have hd (h : ℝ) (hS : h ∈ S) :
      ‖-A.d (y+h) 0 / A.f (y+h) 0 ^ 2‖ ≤ u 0*C^2 := by
    rw [div_eq_mul_inv,← inv_pow,norm_mul,norm_neg,norm_pow]
    have hk := hb' 0 (y+h) ((abs_add_le _ _).trans (add_le_add le_rfl (hr h hS)))
    exact mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) (hu h hS) 2)
      (sq_nonneg _) ((norm_nonneg _).trans hk)
  exact ((A.bound.localBound y hr).scale hd).add ((A.bound_d.localBound y hr).scale hu)

theorem deformation {P : Coeff} (hn : A.f y 0 ≠ 0) (hp : A.normal y 0 = P) :
    ∃ F : Deformation P, F.values = A.normal y := by
  obtain ⟨S,ho,hc,h0,hs,hb⟩ := A.local_control y hn
  refine ⟨⟨A.normal y,A.gradient y,hp,?_,S,ho,hc,h0,
    fun j _ hv => A.normal_deriv y j (hs _ hv),hb⟩,rfl⟩
  filter_upwards [ho.mem_nhds h0] with v hv
  exact inv_mul_cancel₀ (hs v hv)

end Series

end Gaussian

end
end HeatKernel.FirstFoot
