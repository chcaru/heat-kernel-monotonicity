/-
The basis only uses orders below the multiplicity of the common turn.
-/
import FirstFoot.SliceBasis

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j : ℕ}

theorem order_lt {i : Fin (m+1)} (hi : i ≠ 0) : consecutive (m+1) i < m := by
  unfold consecutive
  have hi' : 0 < i.val := Fin.pos_of_ne_zero hi
  omega

theorem at_order (σ : ℕ) (t x : ℝ) (z : ℕ → ℝ) (k : Fin (m+1)) {r : ℕ} (hr : r < m) :
    tableTop m σ t x z (atOrder m r) k = adjusted σ t x r (consecutive (m+1) k) := by
  let i : Fin m := ⟨m-1-r,by omega⟩
  have he : atOrder m r = i.succ := by ext; simp [i,atOrder]; omega
  rw [he,tableTop,Matrix.of_apply,rest]
  rw [show consecutive m i = r by unfold consecutive i; simp; omega]

theorem ladder_congr {a b : ℕ} {c : ℝ} {f g : ℕ → ℝ} (hf : ∀ i, i ≤ a+b → f i = g i) :
    ladder c f b a = ladder c g b a := by
  induction b generalizing a with
  | zero => exact hf _ le_rfl
  | succ b ih =>
    rw [ladder,ladder,ih (a := a+1) (by intros; apply hf; omega),ih (by intros; apply hf; omega)]

theorem changeRows_entry (σ : ℕ) (s t : ℝ) (z : ℕ → ℝ) {i : Fin (d+j+1)} (hi : i ≠ 0)
    (k : Fin (d+j+1)) :
    let q := consecutive (d+j+1) i
    changeRows d j t (tableTop (d+j) σ t (tilt d j s t*t) z) i k =
      row σ d j (min q d) (rightDer d j q) s t (consecutive (d+j+1) k) := by
  intro q
  have hq : q < d+j := order_lt hi
  rw [changeRows,Matrix.of_apply,if_neg hi,row]
  dsimp only
  congr 1
  apply ladder_congr
  intro r hr
  apply at_order
  change r ≤ min q d + rightDer d j q at hr
  unfold rightDer at hr
  split at hr <;> omega

end SliceLimit

end
end HeatKernel.FirstFoot
