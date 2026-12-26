/-
Pairing at an arbitrary vertical line. Strict bounds use only strict interlacing.
-/
import FirstFoot.RayRight
import FirstFoot.RayProduct
import FirstFoot.Reciprocal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

theorem paired_sum (x : ℝ) (h : Tails X) (ha : t ∈ Heights) :
    HasSum (fun i => atom t (x-X i) - atom t (X (2-i)-x))
      (2*(phase X x t - t/2)) := by
  have hs := h.terms x ha
  rw [show 2*(phase X x t - t/2) = phase X x t + phase X x t - t by ring]
  refine (((hs.add ((reverseLabel 2).hasSum_iff.mpr hs))).sub (hasSum_ite_eq (1:ℤ) t)).congr_fun
    fun i => ?_
  change _ = angleTerm X x t i + angleTerm X x t (2-i) - if i = 1 then t else 0
  rw [← neg_sub x (X (2-i))]
  unfold angleTerm
  split_ifs <;> first | omega | linarith only [Atom.refl ha (x-X (2-i))]

theorem difference_cost {f : ℝ → ℝ} {a b : ℤ → ℝ} (hp : ∀ i, a i < b i)
    (hs : ∀ t ∈ Heights, HasSum (fun i => atom t (b i) - atom t (a i)) (2*f t)) :
    Cost f := by
  constructor
  · intro t ht
    have h (i : ℤ) := sub_pos.mpr (Atom.strict ht (hp i))
    have hh := (hs t ht).summable.tsum_pos (fun i => (h i).le) 0 (h 0)
    rw [(hs t ht).tsum_eq] at hh
    linarith only [hh]
  intro u hu v hv huv
  have he := hasSum_le (fun i => normal_order hu hv huv (hp i).le)
    ((hs u hu).div_const (sin u)) ((hs v hv).div_const (sin v))
  rw [mul_div_assoc,mul_div_assoc] at he
  exact le_of_mul_le_mul_left he (by norm_num)

end RayCount

end
end HeatKernel.FirstFoot
