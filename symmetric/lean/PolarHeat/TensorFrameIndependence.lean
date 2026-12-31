/-
Independence of the Hilbert norm from the orthonormal frame at every order.
-/
import PolarHeat.TensorHead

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

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem basis_tensor (T : MultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ E) :
    ∑ w : Fin n → ι, T (a ∘ w)^2 = ∑ w : Fin n → κ, T (b ∘ w)^2 := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique,Fintype.sum_unique]
    exact congrArg (fun v => T v ^ 2) (Subsingleton.elim ..)
  | succ n ih =>
    rw [split_squares,split_squares]
    calc
      _ = ∑ i, ∑ v : Fin n → κ, T.curryLeft (a i) (b ∘ v)^2 :=
        sum_congr rfl fun i _ => ih (T.curryLeft (a i))
      _ = _ := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun v _ => basis_pair (firstSlot T (b ∘ v)) a b

end Geometry.Tensor
end
end PolarHeat
