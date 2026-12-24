/-
Unshifted Laurent coefficients specified by the actual confluent Gaussian determinant.
-/
import FirstFoot.EdgePositive

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

/-- Index k is the Laurent exponent k in the raw Wronskian after removing exp(y x).
The value at nonpositive times is immaterial. -/
def coeff (m : ℕ) (t y : ℝ) : Coeff :=
  if ht : 0 < t then signed m ((expansion m 1 ht).choose.f y) else 0

def IsCoeff (m : ℕ) (t y : ℝ) (a : Coeff) : Prop :=
  ∀ x : ℝ, HasSum (fun k : ℤ => exp ((k+y)*x)*a k) ((bank m m y 1).eval t x)

theorem coeff_rapid (m : ℕ) (ht : 0 < t) (y : ℝ) : Rapid (coeff m t y) := by
  rw [coeff,dif_pos ht]
  exact sign_rapid ((expansion m 1 ht).choose.bound.rapid _) _

theorem coeff_eq (m : ℕ) (ht : 0 < t) (y : ℝ) (k : ℤ) :
    coeff m t y (k+1) = middle m ht y k := by
  simp [coeff,ht,middle,coefficients,Series.sign,Series.center,recenter]

theorem coeff_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (k : ℤ) :
    0 < coeff m t y k := by
  simpa only [← coeff_eq m ht y,sub_add_cancel] using middle_positive hm ht hy hu (k-1)

theorem coeff_spec (m : ℕ) (ht : 0 < t) (y : ℝ) : IsCoeff m t y (coeff m t y) := by
  intro x
  have he : (bank m m y 1).eval t x = exp (y*x)*totalSum (stretch x (coeff m t y)) := by
    rw [(expansion m 1 ht).choose_spec,coeff,dif_pos ht,Wronskians.value,series_real]
    simp
  rw [he]
  refine (((coeff_rapid m ht y x).hasSum).mul_left (exp (y*x))).congr_fun fun k => ?_
  rw [stretch,← mul_assoc,← exp_add,add_mul,add_comm (y*x)]

theorem IsCoeff.unique {a b : Coeff} (ha : IsCoeff m t y a) (hb : IsCoeff m t y b) :
    a = b := by
  have hs {p : Coeff} (hp : IsCoeff m t y p) (x : ℝ) :
      HasSum (stretch x p) (exp (-(y*x))*(bank m m y 1).eval t x) := by
    refine ((hp x).mul_left (exp (-(y*x)))).congr_fun fun k => ?_
    rw [stretch,← mul_assoc,← exp_add]
    congr 2
    ring
  refine determine (c := 0) (fun x => (hs ha x).summable) (fun x => (hs hb x).summable) fun x => ?_
  simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
    (hs ha x).tsum_eq,(hs hb x).tsum_eq]

theorem coeff_unique (m : ℕ) (ht : 0 < t) (y : ℝ) : ∃! a, IsCoeff m t y a :=
  ⟨_,coeff_spec m ht y,fun _ ha => ha.unique (coeff_spec m ht y)⟩

end Edge

end
end HeatKernel.FirstFoot
