/-
The Leibniz formula for covariant derivatives of a scalar function in a chart.
-/
import PolarHeat.TupleEvaluation
import PolarHeat.CovariantSlots

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable {n : ℕ} {u : E → ℝ} {v : Fin n → E}

open Function

variable {T : Args E n → ℝ}

variable {V : Fin n → E → E}

variable [FiniteDimensional ℝ E]

theorem covariant_rule (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ Positive (g y) ∧
    ContDiffAt ℝ ∞ u y) (hv : ∀ i, DifferentiableAt ℝ (V i) x) (a : E) :
    covariant g u (n+1) (x,Fin.cons a (fun i => V i x)) =
      fderiv ℝ (fun y => covariant g u n (y,fun i => V i y)) x a -
        ∑ i, covariant g u n (x,update (fun j => V j x) i
          (fderiv ℝ (V i) x a + coefficients g x a (V i x))) := by
  let w := fun i => V i x
  let d := fun i => fderiv ℝ (V i) x a
  let k := fun i => d i + coefficients g x a (w i)
  have he : drift g x a w = (a,d) - (0,k) := by
    refine Prod.ext (by simp [drift]) ?_
    funext i
    change -coefficients g x a (w i) = d i - (d i + coefficients g x a (w i))
    abel
  obtain ⟨hg,hp,hu⟩ := hr.self_of_nhds
  have hd := (smooth_covariant (g:=g) (u:=u) (x,w) hg hp hu).differentiableAt (by simp)
  rw [covariant_succ,Fin.cons_zero,Fin.tail_cons,evaluate hd hv a]
  rw [he,map_sub,vertical hd (slots _ hr)]

end Geometry.Tensor
end
end PolarHeat
