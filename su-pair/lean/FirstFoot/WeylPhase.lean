/-
The first nonzero Taylor term of a single difference of phases.
Its real factor is sin off the wall and π cos on the wall.
-/
import FirstFoot.WeylLeading

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

def half (x : ℝ) := Complex.exp (π*I*x)

def zeta := oscillation 1

def diffFactor (x y : ℝ) : ℂ := (2*I) * (half x * half y) * Lattice.factor (x-y)

theorem half_pair (x y : ℝ) :
    zeta x - zeta y = (2*I)*(half x * half y)*(sin (π*(x-y)):ℂ) ∧
    zeta x + zeta y = 2*(half x * half y)*(cos (π*(x-y)):ℂ) := by
  let a := (↑(π*(x-y):ℝ):ℂ) * I
  have hu : half x * half y * Complex.exp a = zeta x := by
    rw [half,half,← Complex.exp_add,← Complex.exp_add,zeta,oscillation]
    congr 1
    unfold a freq
    push_cast
    ring
  have hv : half x * half y * Complex.exp (-a) = zeta y := by
    rw [half,half,← Complex.exp_add,← Complex.exp_add,zeta,oscillation]
    congr 1
    unfold a freq
    push_cast
    ring
  rw [← hu,← hv,Complex.ofReal_sin,Complex.ofReal_cos,Complex.sin,Complex.cos,neg_mul]
  constructor
  · change _ = _ * ((Complex.exp (-a) - Complex.exp a)*I/2)
    ring_nf
    rw [Complex.I_sq]
    ring
  · change _ = _ * ((Complex.exp a + Complex.exp (-a))/2)
    ring

theorem difference_initial (x y : ℝ) :
    Initial (fun r => zeta r - zeta y) x (if wall (x-y) then 1 else 0) (diffFactor x y) := by
  have hc (k : ℕ) : ContDiffAt ℝ k (fun r => zeta r - zeta y) x := by
    unfold zeta oscillation
    have e : ContDiffAt ℝ k (fun r : ℝ => (r:ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
    fun_prop
  obtain ⟨hs,hc'⟩ := half_pair x y
  split
  · rename_i hw
    have hz : zeta x - zeta y = 0 := by rw [hs,show sin (π*(x-y)) = 0 from hw]; simp
    refine ⟨hc,fun k hk => ?_,?_⟩
    · have he : k = 0 := by omega
      rw [he,iteratedDeriv_zero]
      exact hz
    · have he : HasDerivAt (fun r => zeta r - zeta y) (freq 1 * zeta x) x :=
        (osc_deriv 1 x).sub_const _
      rw [iteratedDeriv_one,he.deriv,diffFactor,Lattice.factor,if_pos hw,Complex.ofReal_mul]
      rw [← sub_eq_zero.mp hz] at hc'
      simp only [freq,Int.cast_one,mul_one,Nat.factorial_one,Nat.cast_one,one_mul]
      linear_combination (π*I) * hc'
  · rename_i hw
    refine ⟨hc,fun k hk => (Nat.not_lt_zero k hk).elim,?_⟩
    simp only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul,diffFactor,Lattice.factor,
      if_neg hw]
    exact hs

end
end HeatKernel.FirstFoot.Weyl
