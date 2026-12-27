/-
The rise on a minimizing subgroup is independent of the choice
of positive normalization of the heat kernel.
-/
import FirstFoot.GeometricScale

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem rises_of_scale {H K : SU n → ℝ} {c : ℝ} (hc : 0 < c)
    (he : ∀ g, K g = c * H g) (h : Rises H) : Rises K := by
  obtain ⟨X,hX,hs,ht,h0,hg,hv,hl,hp,hm,b,hb,hd,hi⟩ := h
  refine ⟨X,hX,hs,ht,h0,hg,hv,hl,hp,hm,b,hb,?_,?_⟩
  · intro s h
    have ha := (differentiableAt_of_deriv_ne_zero (hd s h).ne').hasDerivAt.const_mul c
    simp_rw [he]
    rw [ha.deriv]
    exact mul_pos hc (hd s h)
  · intro s hs r hr h
    simp only [he]
    exact mul_lt_mul_of_pos_left (hi hs hr h) hc

end
end HeatKernel.FirstFoot.Geometric
