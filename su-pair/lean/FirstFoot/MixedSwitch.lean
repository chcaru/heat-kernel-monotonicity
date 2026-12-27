/-
The first time-dependent series is the determinant. The second is its derivative in the turn.
-/
import FirstFoot.MixedStrip

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

theorem series_deriv (A : Series) (c x y : ℝ) :
    HasDerivAt (fun u => Wronskians.value c (A.f u) x) (Wronskians.value c (A.d y) x) y := by
  let R := |y|+1
  have hy : y ∈ Set.Ioo (-R) R := abs_lt.mp (lt_add_one _)
  obtain ⟨u,hu,he⟩ := A.bound_d R (x-c)
  simp only [Wronskians.value,series_real,Complex.ofReal_re,totalSum]
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun j v => stretch (x-c) (A.f v) j)
    (g' := fun j v => stretch (x-c) (A.d v) j)
    hu isOpen_Ioo isPreconnected_Ioo (fun j v _ => (A.deriv j v).const_mul _)
    (fun j v hv => he j v (abs_lt.mpr hv).le) hy
    (A.bound.rapid y _) hy

def byTime (m σ r : ℕ) (c y : ℝ) : Series := ((log_stripped m r y).choose.sign σ).center c

variable {t : ℝ}

theorem byTime_value (m σ r : ℕ) (c y x : ℝ) (ht : 0 < t) :
    stripped m σ y t x r =
      exp ((y+1)*x)*Wronskians.value c ((byTime m σ r c y).f (log t)) x := by
  have h := (log_stripped m r y).choose_spec σ (log t) x
  simp only [exp_log ht] at h
  rw [byTime,Series.center,Series.sign,recenter_value,← h]
  rw [← mul_assoc,← exp_add,← mul_assoc,← exp_add,
    show (y+1)*x + -x + -(y*x) = 0 by ring,exp_zero,one_mul]

theorem byTime_base (m σ : ℕ) (c y : ℝ) (ht : 0 < t) :
    (byTime m σ 0 c y).f (log t) = (coefficients m 1 σ ht c).f y := by
  apply Eq.symm
  apply coefficient_unique _ _ _ _ _ _ ((byTime m σ 0 c y).bound.rapid _)
  intro x
  rw [Nat.cast_one,one_mul,← byTime_value _ _ _ _ _ _ ht,stripped_zero]

theorem byTime_change (m σ : ℕ) (c y : ℝ) (ht : 0 < t) :
    (byTime m σ 1 c y).f (log t) = (coefficients m 1 σ ht c).d y := by
  let A := coefficients m 1 σ ht c
  refine determine (c := c) ((byTime m σ 1 c y).bound.rapid _) (A.bound_d.rapid y) fun x => ?_
  have hd := prepend_deriv (common m σ) σ y x ht 0
  have he (u : ℝ) : (prepend (common m σ) σ u 0).eval t x =
      exp ((u+1)*x)*Wronskians.value c (A.f u) x := by
    simpa only [bank,A,Nat.cast_one,one_mul] using coefficient_value m 1 σ ht c u x
  simp only [he] at hd
  have h := hd.unique (((((hasDerivAt_id' y).add_const 1).mul_const x).exp).fun_mul
    (series_deriv A c x y))
  apply mul_left_cancel₀ (exp_pos ((y+1)*x)).ne'
  rw [← byTime_value _ _ _ _ _ _ ht,stripped_one,bank,bank,skip,bank,h,he]
  ring

end Mixed

end
end HeatKernel.FirstFoot
