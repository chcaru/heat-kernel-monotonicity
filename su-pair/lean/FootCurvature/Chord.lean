/-
Subtract the osculating line and a quadratic chosen to give equal
endpoint values. Two applications of Rolle give the exact chord formula.
-/
import FootCurvature.Linear

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}
variable {w u : ℝ}
variable {a b v : ℝ}

theorem second_mean {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (hv : 0 < v) :
    ∃ s ∈ Set.Ioo (1-v) 1, f 1 - f (1-v) = v * (g 1 - v/2*h s) := by
  let c := (f (1-v) - f 1 + v*g 1) / v^2
  let F := fun x => f x - (x-1)*g 1 - (x-1)^2*c
  let G := fun x => g x - g 1 - 2*(x-1)*c
  have hF (x) : HasDerivAt F (G x) x := by
    have h₁ := (hasDerivAt_id' x).sub_const 1
    simpa [G,F] using! ((hf x).sub (h₁.mul_const (g 1))).sub ((h₁.pow 2).mul_const c)
  have hG (x) : HasDerivAt G (h x - 2*c) x := by
    simpa [G] using! ((hg x).sub_const (g 1)).sub
      ((((hasDerivAt_id' x).sub_const 1).const_mul 2).mul_const c)
  have hA : F (1-v) = F 1 := by
    unfold F c
    field_simp
    ring
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_zero (sub_lt_self _ hv)
    (fun x _ => (hF x).continuousAt.continuousWithinAt) hA (fun x _ => hF x)
  have hB : G x = G 1 := hx'.trans (by simp [G])
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_zero hx.2
    (fun x _ => (hG x).continuousAt.continuousWithinAt) hB (fun x _ => hG x)
  refine ⟨s,⟨hx.1.trans hs.1,hs.2⟩,?_⟩
  rw [sub_eq_zero.mp hs']
  unfold c
  field_simp
  ring

def jump (d : ℕ) (t u v : ℝ) :=
  lane d t (projection d-u) 1 - lane d t (projection d-u) (1-v)

theorem chord (d : ℕ) (ht : 0 < t) (hv : 0 < v)
    (hy : 0 < projection d-u) (hz : projection d-u < 1) :
    ∃ s ∈ Set.Ioo (1-v) 1, jump d t u v =
        v * (-u*edgeSlope d t (projection d-u) - v/2*bend d t (projection d-u) s) := by
  obtain ⟨s,hs,he⟩ := second_mean (first d ht (projection d-u)) (second d ht _) hv
  rw [at_end d ht hy hz,show projection d-u-projection d = -u by ring] at he
  exact ⟨s,hs,he⟩

end
end HeatKernel.FirstFoot.FootCurvature
