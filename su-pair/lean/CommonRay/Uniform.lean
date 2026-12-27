/-
Uniformity in the compactified time, including the spectral limit.
A Schwarz estimate bounds the derivatives of each entire term on
smaller balls. No differentiation in the compactified time is needed.
-/
import CommonRay.Time
import MatrixHeat.Series

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Metric

def sector (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) :=
  ∑' m : Fiber n h, (shade m.val q : ℂ) * term hn m.val p

def slope (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) :=
  ∑' m : Fiber n h, (shade m.val q : ℂ) • fderiv ℂ (term hn m.val) p

def family (hn : 0 < n) (q : Time) (p : Space n) :=
  ∑ i : Fin n, sector hn i.val q p

def linear (hn : 0 < n) (q : Time) (p : Space n) :=
  ∑ i : Fin n, slope hn i.val q p

theorem sector_sum (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    HasSum (fun m : Fiber n h => (shade m.val q:ℂ) * term hn m.val p) (sector hn h q p) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (term_summable hn p hp h).norm
  intro m
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (shade_small _ _)

theorem sum_regular (hn : 0 < n) (h : ℤ) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    HasFDerivAt (sector hn h q) (slope hn h q p) p ∧
    ContinuousAt (fun z : Time × Space n => slope hn h z.1 z.2) (q,p) := by
  obtain ⟨r,hr,w,hw,hb⟩ := neighborhood hn p hp h
  have hd (m : Fiber n h) : Differentiable ℂ (term hn m.val) :=
    (term_smooth hn m.val).differentiable (by simp)
  have hdb := smaller_bound hd hr hb
  have hds := (hw.add hw).div_const (r/2)
  have bound (m : Fiber n h) (q : Time) (y : Space n) (hy : y ∈ ball p (r/2)) :
      ‖(shade m.val q:ℂ) • fderiv ℂ (term hn m.val) y‖ ≤ (w m + w m) / (r/2) := by
    refine (ContinuousLinearMap.opNorm_smul_le (shade m.val q:ℂ) (fderiv ℂ (term hn m.val) y)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (shade_small _ _)).trans (hdb m y hy)
  constructor
  · have hm := mem_ball_self (x := p) (half_pos hr)
    exact hasFDerivAt_tsum_of_isPreconnected
      (f := fun m : Fiber n h => fun z => (shade m.val q:ℂ)*term hn m.val z)
      (f' := fun m : Fiber n h => fun z => (shade m.val q:ℂ) • fderiv ℂ (term hn m.val) z)
      hds isOpen_ball (convex_ball p (r/2)).isPreconnected
      (fun m y _ => (hd m y).hasFDerivAt.const_mul _) (fun m => bound m q)
      hm (sector_sum hn h q p hp).summable hm
  have hc (m : Fiber n h) : Continuous (fun z : Time × Space n =>
      (shade m.val z.1:ℂ) • fderiv ℂ (term hn m.val) z.2) :=
    (Complex.continuous_ofReal.comp ((shade_cont m.val).comp continuous_fst)).smul
      (((term_smooth hn m.val).continuous_fderiv (by simp)).comp continuous_snd)
  let s : Set (Time × Space n) := Prod.snd ⁻¹' ball p (r/2)
  have hs : s ∈ 𝓝 (q,p) := continuousAt_snd (ball_mem_nhds p (half_pos hr))
  exact (continuousOn_tsum (s := s)
    (f := fun m : Fiber n h => fun z : Time × Space n =>
      (shade m.val z.1:ℂ) • fderiv ℂ (term hn m.val) z.2)
    (fun m => (hc m).continuousOn) hds
    (fun m z hz => bound m z.1 z.2 hz)).continuousAt hs

theorem family_deriv (hn : 0 < n) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    HasFDerivAt (family hn q) (linear hn q p) p :=
  HasFDerivAt.fun_sum (fun i _ => (sum_regular hn (i:Fin n).val q p hp).1)

theorem linear_cont (hn : 0 < n) (q : Time) (p : Space n) (hp : 0 < p.1.re) :
    ContinuousAt (fun z : Time × Space n => linear hn z.1 z.2) (q,p) :=
  tendsto_finsetSum _ (fun i _ => (sum_regular hn (i:Fin n).val q p hp).2)

end
end HeatKernel.FirstFoot.CommonRay
