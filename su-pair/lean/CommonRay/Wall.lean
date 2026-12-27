/-
At finite times compare with the winding determinant in the interior.
Continuity identifies the endpoint value, and the one-sided derivative
identifies the radial derivative there.
-/
import CommonRay.Plot

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {d : ℕ} {a t T y : ℝ}

def projection (d : ℕ) : ℝ := 1/((d+1:ℕ):ℝ)

def Agreement (d : ℕ) (ht : 0 < T) (F : ℝ → ℝ → ℝ) (C B : ℝ) : Prop :=
  ∀ y r : ℝ, 0 < y → y < 1 → 0 < r → r < 1 →
    F y r = C * Radial.onRay d ht y r + B

theorem trace_ray (d : ℕ) (y r : ℝ) : ∑ i, (r • Radial.lift d y) i = 0 := by
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,Radial.trace_zero,mul_zero]

theorem finite_agrees (d : ℕ) (ha : 0 < a) (hat : a ≤ t) (hT : 0 < π^2/t) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, Agreement d hT (trial d a (index hat)) C B := by
  obtain ⟨c,hc,h⟩ := Lattice.universal_agrees d hT
  have hp := Turns.scale_pos (show 0 < d+2 by omega) hT
  refine ⟨factor (d+2) a t * c / Turns.scale (d+2) (π^2/t),
    div_pos (mul_pos (factor_pos _ _ _) hc) hp,
    -(factor (d+2) a t * (Weyl.kernel t (0:Vec (d+2))).re),?_⟩
  intro v r hv hu hr hs
  have hu' := trace_ray d v r
  rw [trial,flat_difference (by omega) ha hat hu',
    Weyl.heat_eq (by omega) (ha.trans_le hat) hu',Complex.ofReal_re,
    h v r hv hu hr hs _ (Radial.represents d hT v r),
    Radial.formula hT hs.ne (Radial.represents d hT v r)]
  ring

theorem from_left {f g : ℝ → ℝ} {v w : ℝ}
    (hf : HasDerivAt f v 1) (hg : HasDerivAt g w 1) (he : f =ᶠ[𝓝[<] 1] g) :
    f 1 = g 1 ∧ v = w := by
  have h : f 1 = g 1 := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  have hd := hg.hasDerivWithinAt.congr_of_eventuallyEq he h
  exact ⟨h,((hf.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
    (hd.derivWithin (uniqueDiffWithinAt_Iio _))⟩

variable {q : Time} {C B : ℝ}

theorem at_wall (ha : 0 < a) (hT : 0 < T)
    (h : Agreement d hT (trial d a q) C B) (hy : 0 < y) (hu : y < 1) :
    trial d a q y 1 = C * Mixed.profile (d+1) T y + B ∧
    radial d a q y 1 = C*((y-projection d)*deriv (Mixed.profile (d+1) T) y) := by
  have hd := ((Radial.radial_derivative d hT hy hu).const_mul C).add_const B
  have he : trial d a q y =ᶠ[𝓝[<] 1] fun r => C * Radial.onRay d hT y r + B := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact h _ _ hy hu hr.1 hr.2
  have hh := from_left (radial_deriv d ha q y 1) hd he
  simp only [Radial.onRay_one] at hh
  exact hh

theorem at_edge (ha : 0 < a) (hT : 0 < T)
    (h : Agreement d hT (trial d a q) C B) (hy : 0 < y) (hu : y < 1) :
    edge d a q y = C * deriv (Mixed.profile (d+1) T) y := by
  have hh := (SlopeLimit.profile_slope (Nat.succ_pos d) hT hy hu).differentiableAt.hasDerivAt
  apply (edge_deriv d ha q y).unique
  apply ((hh.const_mul C).add_const B).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with v hv hv'
  exact (at_wall ha hT h hv hv').1

theorem finite_identity (d : ℕ) (ha : 0 < a) (hat : a ≤ t) (hy : 0 < y) (hu : y < 1) :
    radial d a (index hat) y 1 = (y-projection d) * edge d a (index hat) y := by
  have ht := ha.trans_le hat
  have hT : 0 < π^2/t := by positivity
  obtain ⟨C,_,B,h⟩ := finite_agrees d ha hat hT
  rw [(at_wall ha hT h hy hu).2,at_edge ha hT h hy hu,mul_left_comm]

end
end HeatKernel.FirstFoot.CommonRay
