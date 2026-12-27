/-
The selected Fourier coefficient is an absolutely convergent traceless Gaussian lattice sum.
-/
import FirstFoot.LatProject

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ} {r : Orders n} {u : Vec n} {t b : ℝ} {σ : ℕ} {w : Fin n → ℤ}

theorem level_formula (ht : 0 < t) (hu : ∑ i, u i = 0) (hc : Complete r u)
    {a : Coeff} (h : Expansion σ r t (recenter u w b) a) :
    reduced n σ t b (∑ i, w i) a = signed σ (level r t u) := by
  have hp := project ht hu h
  have hl (x : ℝ) : HasSum (stretch x (signed σ (level r t u))) (moments σ r u t x).det := by
    simpa only [hu,add_zero] using! grouped σ hc ht x
  refine determine (c := 0) (fun x => (hp x).summable) (fun x => (hl x).summable) fun x => ?_
  simp only [Wronskians.value,series_real,Complex.ofReal_re,sub_zero,totalSum,
    (hp x).tsum_eq,(hl x).tsum_eq]

theorem level_zero (ht : 0 < t) (hu : ∑ i, u i = 0) (hc : Complete r u)
    {a : Coeff} (h : Expansion σ r t (recenter u w b) a) :
    level r t u 0 = wave σ (∑ i, w i) * exp (n*(t*b^2)) * a (∑ i, w i) := by
  have he := congrFun (level_formula ht hu hc h) 0
  simpa [signed,reduced,wave] using he.symm

theorem sum_zero (ht : 0 < t) (hu : ∑ i, u i = 0) (hc : Complete r u)
    {a : Coeff} (h : Expansion σ r t (recenter u w b) a) :
    HasSum (fun v : Fiber n 0 => lifted r t u v.val)
      (wave σ (∑ i, w i) * exp (n*(t*b^2)) * a (∑ i, w i)) :=
  (level_zero ht hu hc h) ▸ level_sum hc ht 0

end Lattice

end
end HeatKernel.FirstFoot
