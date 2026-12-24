/-
Translate by one real period in every endpoint derivative, including confluent ones.
-/
import FirstFoot.ZeroFactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {T : ℝ}

theorem wave_shift (σ : ℕ) (j : ℤ) : wave σ (j+1) = (-1)^σ * wave σ j := by
  rw [wave,wave,mul_comm σ,mul_comm σ,pow_mul,pow_mul,sign_add]
  rw [mul_pow,mul_comm]; simp

def pascal (k : ℕ) (M : ℕ → ℝ) := ∑ i ∈ range (k+1), k.choose i * M i

theorem shift_atom (σ k : ℕ) (j : ℤ) (y T x : ℝ) :
    Gaussian.atom σ k (j+1) y T (x+2*T) = (-1)^σ * exp (x+T) *
      pascal k (fun i => Gaussian.atom σ i j y T x) := by
  have hh : pascal k (fun i => Gaussian.atom σ i j y T x) =
      wave σ j * ((j:ℝ)+y+1)^k * exp (-T*(j+y)^2+(j+y)*x) := by
    rw [pascal,add_pow,mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Gaussian.atom,one_pow]
    ring
  rw [hh,Gaussian.atom,wave_shift,Int.cast_add,Int.cast_one,
    show (j:ℝ)+1+y = j+y+1 by ring,
    show -T*((j:ℝ)+y+1)^2+((j:ℝ)+y+1)*(x+2*T) =
      x+T+(-T*(j+y)^2+(j+y)*x) by ring,exp_add]
  ring

theorem shift_moment (σ k : ℕ) (ht : 0 < T) (y x : ℝ) :
    moment σ k y T (x+2*T) = (-1)^σ*exp (x+T)*pascal k (fun i => moment σ i y T x) := by
  have he := hasSum_sum (s := range (k+1))
    (f := fun i j => (k.choose i:ℝ)*Gaussian.atom σ i j y T x)
    (a := fun i => (k.choose i:ℝ)*moment σ i y T x)
    (fun i _ => (atom_sum σ i y x ht).hasSum.mul_left _)
  rw [moment,← (Equiv.addRight (1:ℤ)).tsum_eq]
  exact ((he.mul_left ((-1)^σ * exp (x+T))).congr_fun fun j =>
    shift_atom σ k j y T x).tsum_eq

theorem shift_column (σ r k : ℕ) (ht : 0 < T) (y x : ℝ) :
    column σ y T (x+2*T) r k =
      (-1)^σ*exp (x+T)*pascal k (column σ y T x r) := by
  induction r generalizing y with
  | zero => exact shift_moment _ _ ht y x
  | succ r ih =>
    have hd := HasDerivAt.fun_sum (u := range (k+1))
      (A := fun i z => (k.choose i:ℝ)*column σ z T x r i)
      (A' := fun i => (k.choose i:ℝ)*column σ y T x (r+1) i)
      (fun i _ => (column_turn σ i ht y x r).const_mul _)
    exact Jets.Spatial.same (column_turn σ k ht y (x+2*T) r)
      (hd.const_mul ((-1)^σ * exp (x+T))) ih

end ThetaRows

end
end HeatKernel.FirstFoot
