/-
Simplicity in the multiplicative variable and exhaustion of all zeros off the origin.
-/
import ClassicalGroups.HankelLaw
import FirstFoot.SampleSimple
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

namespace Row

variable (R : Row n T) {w : ℂ}

include R in
theorem regular (ht : 0 < t) (e : π^2/t = T) (hw : w ≠ 0) :
    DifferentiableAt ℂ (G n t) w := by
  let L : ℂ → ℂ := fun y => Complex.log w + Complex.log (y/w)
  have hl : DifferentiableAt ℂ L w :=
    (Complex.differentiableAt_log (show w/w ∈ Complex.slitPlane by
      rw [div_self hw]; exact Complex.one_mem_slitPlane)).comp (f := fun y => y/w) w
      (differentiableAt_id.div_const w) |>.const_add _
  have h := ((canon_entire R.tails 0 _).comp w hl).mul_const (G n t 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hw] with y hy
  change G n t y = canon R.tails 0 (L y) * G n t 1
  unfold L
  rw [← R.log_chart ht e,Complex.exp_add,Complex.exp_log hw,
    Complex.exp_log (div_ne_zero hy hw),mul_div_cancel₀ _ hw]

include R in
theorem simple (ht : 0 < t) (e : π^2/t = T) (hw : w ≠ 0) (h : G n t w = 0) :
    deriv (G n t) w ≠ 0 := by
  have h' := R.log_chart ht e (Complex.log w)
  rw [Complex.exp_log hw,h] at h'
  have hz := (mul_eq_zero.mp h'.symm).resolve_right (R.unit_ne ht e)
  have hn := canon_simple R.tails R.ordered.strict 0 _ hz
  have hg : HasDerivAt (G n t) (deriv (G n t) w) (Complex.exp (Complex.log w)) := by
    rw [Complex.exp_log hw]
    exact (R.regular ht e hw).hasDerivAt
  have hd := hg.comp (Complex.log w) (Complex.hasDerivAt_exp (Complex.log w))
  have hc := ((canon_entire R.tails 0 (Complex.log w)).hasDerivAt.mul_const (G n t 1))
  have hh : HasDerivAt (fun z => G n t (Complex.exp z))
      (deriv (canon R.tails 0) (Complex.log w) * G n t 1) (Complex.log w) :=
    hc.congr_of_eventuallyEq (Eventually.of_forall (R.log_chart ht e))
  intro hd'
  have he := hd.unique hh
  rw [hd',zero_mul] at he
  exact mul_ne_zero hn (R.unit_ne ht e) he.symm

def zeroAt (i : ℤ) : ℂ := -(exp (R.X i):ℂ)

theorem zero_eq (i : ℤ) : R.zeroAt i = Complex.exp (pt (R.labels (i+1)) π) := by
  rw [pt,Complex.exp_add,Complex.exp_pi_mul_I,← Complex.ofReal_exp]
  simp [zeroAt,labels,relabel]

theorem zeros (ht : 0 < t) (e : π^2/t = T) (hw : w ≠ 0) :
    G n t w = 0 ↔ ∃ i : ℤ, w = R.zeroAt i := by
  constructor
  · intro h
    have h' := R.log_chart ht e (Complex.log w)
    rw [Complex.exp_log hw,h] at h'
    have hz := (mul_eq_zero.mp h'.symm).resolve_right (R.unit_ne ht e)
    obtain ⟨i,k,hk⟩ := no_other R.tails R.ordered.strict 0 hz
    refine ⟨i-1,?_⟩
    rw [R.zero_eq,sub_add_cancel,← Complex.exp_log hw]
    exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨k,hk⟩
  · rintro ⟨i,rfl⟩
    rw [R.zero_eq,R.log_chart ht e,vanishes,zero_mul]

end Row
end
end HeatKernel.FirstFoot.Winding
