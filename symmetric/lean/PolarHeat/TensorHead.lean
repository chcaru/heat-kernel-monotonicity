/-
Separate the first slot of a multilinear tensor in the sum of squares.
-/
import PolarHeat.TensorPairing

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

def firstSlot (T : MultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ) (v : Fin n → E) :
    E →ₗ[ℝ] ℝ where
  toFun := fun x => T.curryLeft x v
  map_add' := by intro x y; rw [map_add]; rfl
  map_smul' := by intro r x; rw [map_smul]; rfl

theorem split_squares (T : MultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ)
    (a : OrthonormalBasis ι ℝ E) :
    ∑ w : Fin (n+1) → ι, T (a ∘ w)^2 =
      ∑ i, ∑ v : Fin n → ι, T.curryLeft (a i) (a ∘ v)^2 := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
  change T (a ∘ Fin.cons i v)^2 = _
  rw [Fin.comp_cons,MultilinearMap.curryLeft_apply]

end Geometry.Tensor
end
end PolarHeat
