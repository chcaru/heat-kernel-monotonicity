/-
Differentiating absolutely converging positive-time Laplace sums.
-/
import ClassicalGroups.SymmetricVariance
import ClassicalGroups.BridgeCenter

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


section
variable {ι : Type} {U W : ι → ℝ} {Y : ℝ → ℝ}

def terms (U W : ι → ℝ) (t : ℝ) := fun i => U i * exp (-t*W i)
def insert (U W : ι → ℝ) (t : ℝ) := fun i => W i * terms U W t i

theorem insert_sum (hw : ∀ i, 0 ≤ W i)
    (h : ∀ r : ℝ, 0 < r → Summable (terms U W r)) (ht : 0 < t) :
    Summable (insert U W t) := by
  have hh : 0 < t/2 := by positivity
  refine ((h _ hh).norm.mul_left ((t/2)⁻¹)).of_norm_bounded fun i => ?_
  have he : W i * exp (-t*W i) ≤ (t/2)⁻¹ * exp (-(t/2)*W i) := by
    rw [inv_mul_eq_div,le_div_iff₀ hh]
    have hl := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (t/2*W i))) (exp_pos (-t*W i)).le
    rw [← exp_add,show t/2*W i + -t*W i = -(t/2)*W i by ring] at hl
    linarith only [hl]
  simp only [insert,terms,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hw i),abs_of_pos (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (U i))]

theorem laplace_time (hw : ∀ i, 0 ≤ W i)
    (h : ∀ r : ℝ, 0 < r → HasSum (terms U W r) (Y r)) (ht : 0 < t) :
    HasDerivAt Y (-(∑' i, insert U W t i)) t := by
  have hs : 0 < t/2 := by positivity
  have hh : t ∈ Set.Ioi (t/2) := half_lt_self ht
  have hi := insert_sum hw (fun r hr => (h r hr).summable) hs
  rw [← tsum_neg]
  refine (hasDerivAt_tsum_of_isPreconnected
    (g := fun i r => terms U W r i) (g' := fun i r => -insert U W r i)
    hi.norm isOpen_Ioi isPreconnected_Ioi ?_ ?_ hh (h t ht).summable hh).congr_of_eventuallyEq ?_
  · intro i r _
    refine ((((hasDerivAt_id' r).neg.mul_const (W i)).exp).const_mul (U i)).congr_deriv ?_
    simp only [insert,terms,Pi.neg_apply];ring
  · intro i r hr
    simp only [norm_neg,insert,terms,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hr)) (hw i)))
      (abs_nonneg _)) (abs_nonneg _)
  exact (lt_mem_nhds ht).mono fun r hr => (h r hr).tsum_eq.symm

end

theorem moment_t (ht : 0 < t) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun s => moment (lattice s) coord k z)
      (-moment (lattice t) coord (k+2) z) t := by
  let W := fun i : ℤ => coord i^2
  let U := fun i : ℤ => coord i ^ k * exp (z*coord i)
  have h (r : ℝ) (hr : 0 < r) :
      HasSum (terms U W r) (moment (lattice r) coord k z) := by
    refine ((scalar_tilts hr).sum k z).hasSum.congr_fun fun i => ?_
    unfold terms term lattice W U coord; ring
  apply (laplace_time (fun i => sq_nonneg (coord i)) h ht).congr_deriv
  congr 1
  apply tsum_congr
  intro i
  simp only [insert,terms,term,U,lattice,coord,pow_add];ring

def qsum (m : Config n) := ∑ i, coord (m i)^2
def bundle (z : ℝ) (m : Config n) := volume m * exp (z*total m)
def quad (n : ℕ) (t z : ℝ) := ∑' m : Config n, insert (bundle z) qsum t m

theorem bundle_sum (n : ℕ) (ht : 0 < t) (z : ℝ) :
    HasSum (terms (bundle (n:=n) z) qsum t) (hankel n t z) := by
  exact (determinant n ht z).congr_fun fun m => by
    simp only [terms,bundle,qsum,weight];ring
end
end HeatKernel.FirstFoot.Ensemble
