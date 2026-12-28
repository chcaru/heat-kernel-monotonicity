/-
Shifted lattice partition functions. Logarithmic curvature and the adjacent-size Toda equation.
-/
import ClassicalGroups.HankelWeights

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def y (n : ℕ) (s : ℝ) := s - ((n:ℝ)-1)/2
def tilt (n : ℕ) (t s : ℝ) := -2*t*y n s
def H (n : ℕ) (t s : ℝ) := exp (-t*n*(y n s)^2) * hankel n t (tilt n t s)
def L (n : ℕ) (t s : ℝ) := log (H n t s)
def R (n : ℕ) (t s : ℝ) :=
  let z := tilt n t s
  deriv (deriv (hankel n t)) z / hankel n t z - (deriv (hankel n t) z / hankel n t z)^2

theorem H_pos (n : ℕ) (ht : 0 < t) (s : ℝ) : 0 < H n t s :=
  mul_pos (exp_pos _) (hankel_pos n ht _)

theorem smooth (n : ℕ) (ht : 0 < t) : ContDiff ℝ ∞ (hankel n t) :=
  (hankel_eq n ht).symm ▸ (joint_tilts n ht).smooth 0

theorem log_smooth (n : ℕ) (ht : 0 < t) : ContDiff ℝ ∞ (L n t) := by
  refine ContDiff.log ?_ fun s => (H_pos n ht s).ne'
  unfold H tilt y
  have h := smooth n ht
  fun_prop

theorem H_empty (_ht : 0 < t) (s : ℝ) : H 0 t s = 1 := by
  simp [H,hankel,block,minor,det]

theorem L_empty (ht : 0 < t) : L 0 t = fun _ => 0 := by ext; simp [L,H_empty ht]

theorem toda (ht : 0 < t) (n : ℕ) (s : ℝ) :
    R (n+1) t s = H n t (s-1/2)*H (n+2) t (s+1/2) / H (n+1) t s^2 := by
  have ha : y n (s-1/2) = y (n+1) s := by simp [y];ring
  have hb : y (n+2) (s+1/2) = y (n+1) s := by simp [y];ring
  rw [H,H,H,tilt,tilt,tilt,ha,hb,mul_pow,mul_mul_mul_comm,← exp_add,
    show -t*n*y (n+1) s^2 + -t*↑(n+2:ℕ)*y (n+1) s^2 =
      -t*↑(n+1:ℕ)*y (n+1) s^2 + -t*↑(n+1:ℕ)*y (n+1) s^2 by push_cast;ring,
    exp_add,← sq,mul_div_mul_left _ _ (by positivity),← bilinear ht]
  simp only [R,tilt]
  have := hankel_pos (n+1) ht (-2*t*y (n+1) s)
  field_simp

theorem R_pos (ht : 0 < t) (n : ℕ) (s : ℝ) : 0 < R (n+1) t s := by
  rw [toda ht]
  exact div_pos (mul_pos (H_pos _ ht _) (H_pos _ ht _)) (sq_pos_of_pos (H_pos _ ht _))

theorem log_toda (ht : 0 < t) (n : ℕ) :
    (fun s => log (R (n+1) t s)) =
    fun s => L n t (s-1/2) + L (n+2) t (s+1/2) - 2 * L (n+1) t s := by
  ext s
  rw [toda ht,log_div (mul_pos (H_pos _ ht _) (H_pos _ ht _)).ne'
    (sq_pos_of_pos (H_pos _ ht _)).ne',log_mul (H_pos _ ht _).ne' (H_pos _ ht _).ne',log_pow]
  simp only [L,Nat.cast_ofNat]
end
end HeatKernel.FirstFoot.Ensemble
