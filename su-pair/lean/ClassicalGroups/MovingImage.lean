/-
Moving affine walls. The scalar heat identities for a Galilean translate.
-/
import ClassicalGroups.FirstTransition
import FirstFoot.RadialTranspose

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


def span (a c t : ℝ) := a-c*t
def shift (a c t v x : ℝ) := x + span a c t * v
def factor (a c t v x : ℝ) := exp (a*c*v^2 - (x+a*v)^2/t)
def f (a c t v : ℝ) (k : ℕ) (x : ℝ) := shift a c t v x ^ k * factor a c t v x

def fx (a c t v : ℝ) (k : ℕ) (x : ℝ) :=
  k*f a c t v (k-1) x - (2*(x+a*v)/t)*f a c t v k x
def ft (a c t v : ℝ) (k : ℕ) (x : ℝ) :=
  -(c*v)*k*f a c t v (k-1) x + ((x+a*v)^2/t^2)*f a c t v k x

theorem spatial (a c t v : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (f a c t v k) (fx a c t v k x) x := by
  have h := hasDerivAt_id' x
  refine (((h.add_const (span a c t*v)).fun_pow k).fun_mul
    ((((h.add_const (a*v)).fun_pow 2).div_const t).const_sub (a*c*v^2)).exp).congr_deriv ?_
  unfold fx f factor shift
  ring

theorem temporal (a c : ℝ) (ht : 0 < t) (v : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun s => f a c s v k x) (ft a c t v k x) t := by
  have h := hasDerivAt_id' t
  refine (((((h.const_mul c).const_sub a).mul_const v).const_add x |>.fun_pow k).fun_mul
    (((hasDerivAt_const t ((x+a*v)^2)).div h ht.ne').const_sub (a*c*v^2)).exp).congr_deriv ?_
  unfold ft f factor shift span
  simp only [Pi.div_apply]
  ring

theorem reduction (a c : ℝ) (ht : 0 < t) (v : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fx a c t v k)
      (4*ft a c t v k x - ((4*k+2)/t)*f a c t v k x +
        k*((k:ℝ)-1)*f a c t v (k-2) x) x := by
  have h := (((hasDerivAt_id' x).add_const (a*v)).const_mul 2).div_const t
  refine (((spatial a c t v (k-1) x).const_mul (k:ℝ)).fun_sub
    (h.fun_mul (spatial a c t v k x))).congr_deriv ?_
  cases k with
  | zero =>
    simp [fx,ft]; ring
  | succ k =>
    have he : f a c t v (k+1) x = (x+(a-c*t)*v)*f a c t v k x := by
      rw [f,pow_succ',f,shift,span]; ring
    simp only [fx,ft,he,Nat.succ_sub_one,Nat.cast_succ,show k+1-2=k-1 by omega]
    field_simp
    ring
end
end HeatKernel.FirstFoot.Bridge
