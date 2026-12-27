/-
Three consecutive Taylor coefficients at a zero of arbitrary order.
Subtract the leading monomial and reuse the two-term division lemma.
-/
import FirstFoot.RadialDerivative
import FirstFoot.SharpLimit

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {a b c e z w y : ℝ} {f g : ℝ → ℝ}

def Three (d : ℕ) (f : ℝ → ℝ) (a b c : ℝ) :=
  Expansion (d+1) (fun h => f h - (a/d.factorial)*h^d) b c

theorem Three.add (hf : Three d f a b c) (hg : Three d g e z w) :
    Three d (fun h => f h + g h) (a+e) (b+z) (c+w) := by
  unfold Three at *
  convert hf.add hg using 1
  funext x
  ring

theorem Three.scale (hf : Three d f a b c) (r : ℝ) :
    Three d (fun h => r*f h) (r*a) (r*b) (r*c) := by
  unfold Three at *
  convert hf.scale r using 1
  funext x
  ring

theorem Three.zero (hd : ∀ h, HasDerivAt f (g h) h)
    (hg : HasDerivAt g c 0) : Three 0 f (f 0) (g 0) c := by
  simp only [Three,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one]
  exact raise (fun h => (hd h).sub_const _) (sub_self _) (order_zero hg)

theorem Three.raise (hd : ∀ h, HasDerivAt f (g h) h) (hz : f 0 = 0)
    (he : Three d g a b c) : Three (d+1) f a b c := by
  have hf (x : ℝ) :
      HasDerivAt (fun h => f h - (a/(d+1).factorial)*h^(d+1))
        (g x - (a/d.factorial)*x^d) x := by
    refine ((hd x).fun_sub (((hasDerivAt_id' x).pow (d+1)).const_mul
      (a/(d+1).factorial))).congr_deriv ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    have hn : (↑(d+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  exact Radial.raise hf (by simp [hz]) he

theorem expand_three {F : ℕ → ℕ → ℝ → ℝ} (h : System d y F)
    (l r k : ℕ) (hl : r+l ≤ d) :
    Three l (F r k) (F (r+l) k 0)
      (F (r+l+1) k 0 + (l+1)*y*F (r+l) (k+1) 0)
      (F (r+l+2) k 0 + (l+2)*y*F (r+l+1) (k+1) 0 +
        ((l+1)*(l+2)/2)*y^2*F (r+l) (k+2) 0) := by
  induction l generalizing r k with
  | zero =>
    have hh := Three.zero (h.1 r k) ((h.1 (r+1) k 0).fun_add ((h.1 r (k+1) 0).const_mul y))
    simp only [Nat.cast_zero,zero_add,one_mul,Nat.add_zero]
    convert hh using 1
    ring
  | succ l ih =>
    have h0 := ih (r+1) k (by omega)
    have h1 := ih r (k+1) (by omega)
    have ha := Three.raise (h.1 r k) (h.2 r (by omega) k) (h0.add (h1.scale y))
    simp only [h.2 (r+l) (by omega),mul_zero,add_zero,show r+1+l = r+l+1 by omega] at ha
    rw [Nat.add_succ r l,Nat.cast_succ]
    convert ha using 1 <;> ring

end
end HeatKernel.FirstFoot.FootCurvature
