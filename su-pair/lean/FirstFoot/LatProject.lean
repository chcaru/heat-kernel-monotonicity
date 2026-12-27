/-
The centered coefficients after removing the Gaussian cost of the mean coordinate.
-/
import FirstFoot.LatFiber

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {r : Orders n} {u : Vec n} {t b : ℝ} {σ : ℕ} {w : Fin n → ℤ}

def reduced (n σ : ℕ) (t b : ℝ) (k : ℤ) (a : Coeff) : Coeff :=
  fun j => wave σ k * exp (n*(t*b^2)+2*t*b*j) * a (j+k)

theorem reduce (a : Coeff) (n σ : ℕ) (t b x : ℝ) (k j : ℤ) :
    stretch x (reduced n σ t b k a) j =
      (wave σ k * exp (-(n*(t*b^2+b*x)))) *
        (exp ((((j+k:ℤ):ℝ)+(n*b-k))*(x+2*t*b))*a (j+k)) := by
  rw [stretch,reduced,Int.cast_add]
  have he : (j:ℝ)*x + (n*(t*b^2)+2*t*b*j) =
      -(n*(t*b^2+b*x))+((j+k)+(n*b-k))*(x+2*t*b) := by ring
  rw [← mul_assoc,mul_left_comm (exp _),← exp_add,he,exp_add]
  ring

theorem cancellation (σ : ℕ) (k : ℤ) (n : ℕ) (t b x : ℝ) :
    (wave σ k * exp (-(n*(t*b^2+b*x)))) * (wave σ k * scale t b x^n) = 1 := by
  rw [scale,← exp_nat_mul,exp_neg,mul_mul_mul_comm,wave_sq,one_mul,
    inv_mul_cancel₀ (exp_pos _).ne']

def Expansion (σ : ℕ) (r : Orders n) (t : ℝ) (y : Vec n) (a : Coeff) : Prop :=
  ∀ x : ℝ, HasSum (fun i : ℤ => exp ((i + ∑ j, y j)*x)*a i) (moments σ r y t x).det

theorem project (ht : 0 < t) (hu : ∑ i, u i = 0) {a : Coeff}
    (h : Expansion σ r t (recenter u w b) a) (x : ℝ) :
    HasSum (stretch x (reduced n σ t b (∑ i, w i) a)) (moments σ r u t x).det := by
  have he := h (x+2*t*b)
  rw [translated σ r u w ht] at he
  have hs : ∑ i, recenter u w b i = n*b - ↑(∑ i, w i) := by
    simp [recenter,sum_sub_distrib,sum_add_distrib,hu]
  rw [hs] at he
  have hh := (Equiv.addRight (∑ i, w i)).hasSum_iff.mpr he
  have hp := hh.mul_left (wave σ (∑ i, w i)*exp (-(n*(t*b^2+b*x))))
  rw [← mul_assoc,cancellation,one_mul] at hp
  exact hp.congr_fun fun j => reduce a n σ t b x (∑ i, w i) j

end Lattice

end
end HeatKernel.FirstFoot
