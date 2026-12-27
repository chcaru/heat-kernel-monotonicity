/-
Equality after multiplication by the Weyl denominator determines
the value of a continuous candidate at every multiplicity. This
argument never divides by an ordinary determinant on a wall.
-/
import FirstFoot.WeylSectorLimit

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def dividedKernel (t : ℝ) (u : Vec n) (e : ℝ) :=
  (∑ h : Fin n, divided t u h.val e) / (n.factorial:ℂ)

theorem dividedKernel_limit (ht : 0 < t) (hu : ∑ i, u i = 0) :
    Tendsto (dividedKernel t u) (𝓝[≠] 0)
      (𝓝 (kernel t u * (jets u (staircase n)).det)) := by
  rw [kernel,div_mul_eq_mul_div,sum_mul]
  exact (tendsto_finsetSum univ fun h _ => divided_limit ht hu h.val).div_const _

theorem dividedKernel_exact (hn : 0 < n) (hu : ∑ i, u i = 0) (t e : ℝ) :
    kernel t (slide u e) * delta (slide u e) =
      (e:ℂ)^totalOrder u * dividedKernel t u e := by
  simp only [kernel,div_mul_eq_mul_div,sum_mul,divided_exact hn hu,dividedKernel,
    ← mul_sum,mul_div_assoc]

theorem recover_walls (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0)
    {F : Vec n → ℂ} (hc : ContinuousAt F u)
    (he : ∀ v : Vec n, ∑ i, v i = 0 → F v * delta v = kernel t v * delta v) :
    F u = kernel t u := by
  apply mul_right_cancel₀ (denominator_ne hu)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hc.tendsto.comp (slide_limit u)).mul (shifted_limit u (staircase n)))
    (dividedKernel_limit ht hu) ?_
  filter_upwards [self_mem_nhdsWithin] with e h
  have hnz : e ≠ 0 := h
  apply mul_left_cancel₀ (pow_ne_zero (totalOrder u) (Complex.ofReal_ne_zero.mpr hnz))
  have ha := he (slide u e) (slide_sum hn hu e)
  rw [dividedKernel_exact hn hu,delta,slide_det,mul_left_comm] at ha
  exact ha

end
end HeatKernel.FirstFoot.Weyl
