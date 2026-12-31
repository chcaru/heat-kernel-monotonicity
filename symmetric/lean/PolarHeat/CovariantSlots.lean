/-
Every iterated covariant derivative is multilinear, without symmetrization.
-/
import PolarHeat.VariationDerivative
import PolarHeat.CovariantSmooth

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

variable [FiniteDimensional ℝ E]

theorem covariant_succ (w : Fin (n+1) → E) :
    covariant g u (n+1) (x,w) =
      fderiv ℝ (covariant g u n) (x,Fin.tail w) (drift g x (w 0) (Fin.tail w)) := rfl

theorem slots (n : ℕ) (hr : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ Positive (g y) ∧
    ContDiffAt ℝ ∞ u y) : Slots (fun w => covariant g u n (x,w)) := by
  induction n generalizing x with
  | zero => intro v i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨hg,hp,hu⟩ := hr.self_of_nhds
    have hd (v : Fin n → E) := (smooth_covariant (g:=g) (u:=u) (x,v) hg hp hu).differentiableAt (by simp)
    have hs (a : E) := slots_variation (g:=g) hd (hr.eventually_nhds.mono fun _ h => ih h) a
    intro v i a b r
    induction i using Fin.cases with
    | zero =>
      simp only [covariant_succ,Fin.tail_update_zero,update_self,drift_linear,map_add,map_smul,
        smul_eq_mul]
    | succ i =>
      simp only [covariant_succ,Fin.tail_update_succ,update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      exact hs (v 0) (Fin.tail v) i a b r

end Geometry.Tensor
end
end PolarHeat
