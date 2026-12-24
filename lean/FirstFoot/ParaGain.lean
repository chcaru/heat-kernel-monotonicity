/-
The lower determinant bounds the time growth rate at every nonzero spatial peak.
-/
import FirstFoot.ParaPeak

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

def loss (n t v q b c d : ℝ) :=
  n/(2*t) + n*(n-1)*v^2/4 + (c-d-n*v*b)/q

theorem gain {n t v K p a r h q b c d : ℝ}
    (ht : 0 < t) (hp : p ≠ 0) (hq : q ≠ 0) (ha : a = n*v/2*p)
    (hr : p*(t*(r-n*v/2*a) - n/2*p) ≤ 0)
    (he : h*q - p*d + (r*q - 2*a*b + p*c) = 0)
    (hk : loss n t v q b c d < K) :
    0 < p * (rate n K v*p + h + v*a) := by
  have hi : p * (rate n K v*p + h + v*a) = p^2 * (K-loss n t v q b c d)
      - p*(t*(r-n*v/2*a) - n/2*p)/t := by
    subst a
    unfold rate loss
    field_simp
    linear_combination 16*t*he
  rw [hi,sub_pos]
  exact (div_nonpos_of_nonpos_of_nonneg hr ht.le).trans_lt
    (mul_pos (sq_pos_of_ne_zero hp) (sub_pos.mpr hk))

variable {n m σ : ℕ} {t s T v K : ℝ} {f : Heat n} {g : Heat m}

def penalty (n : ℕ) (g : Heat m) (t v : ℝ) :=
  loss n t v (g.eval t (t*v)) (g.slope t (t*v)) (g.wr.P t (t*v)).c (g.wr.K t (t*v)).a

theorem grow (hh : Jets.Bilinear 1 f.wr g.wr) (ht : 0 < t) (hq : g.eval t (t*v) ≠ 0)
    (hk : penalty n g t v < K) (hn : gauge f K t v ≠ 0)
    (hl : IsLocalMax (fun x => gauge f K t x ^ 2) v) :
    ∃ a, 0 < a ∧ HasDerivAt (fun r => gauge f K r v ^ 2) a t := by
  obtain ⟨hp,ha,hr⟩ := critical ht hn hl
  have he := hh t ht (t*v)
  rw [Jets.heat,one_mul] at he
  have hi := gain ht hp hq ha hr he hk
  refine ⟨_,?_,square_deriv (time_deriv f ht K v)⟩
  unfold gauge
  rw [mul_assoc 2,mul_mul_mul_comm]
  exact mul_pos two_pos (mul_pos (by positivity) hi)

end Parabolic

end
end HeatKernel.FirstFoot
