/-
All lower turn derivatives are already present, for every choice of spatial orders.
-/
import FirstFoot.GaussLower

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {n m : ℕ}

def table (w : Orders n) (f : Heat m) (t x : ℝ) : Fin m → Vec n :=
  fun j i => f.p t x (w i) j

def HasLower (f : Heat m) (σ : ℕ) (y : ℝ) (r : ℕ) :=
  ∀ q, q < r → ∃ j : Fin m, ∀ t x k, f.p t x k j = column σ y t x q k

theorem HasLower.next {f : Heat m} {σ r : ℕ} {y : ℝ} (h : HasLower f σ y r) :
    HasLower (prepend f σ y r) σ y (r+1) := by
  intro q hq
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hl | rfl
  · obtain ⟨i,hi⟩ := h q hl
    exact ⟨i.succ,fun t x k => by simp [prepend,hi]⟩
  exact ⟨0,fun t x k => by simp [prepend]⟩

theorem has_lower (m σ : ℕ) (y : ℝ) (r : ℕ) : HasLower (bank m σ y r) σ y r := by
  induction r with
  | zero => exact fun q hq => False.elim (by omega)
  | succ r ih => exact ih.next

theorem common_lower (m σ : ℕ) : HasLower (common m σ) σ 0 m := by
  intro q hq
  let j : Fin m := ⟨m-1-q,by omega⟩
  have he : consecutive m j = q := by unfold consecutive j; simp; omega
  exact ⟨j,fun t x k => by simp [common,he]⟩

theorem extend_common (m σ : ℕ) :
    common (m+1) σ = prepend (common m σ) σ 0 m := by
  have he : (common (m+1) σ).p = (prepend (common m σ) σ 0 m).p := by
    funext t x k j
    cases j using Fin.cases <;> simp only [common,prepend,cons_top,top_zero,top_succ,
      Fin.cons_zero,Fin.cons_succ]
  generalize common (m+1) σ = a at *
  generalize prepend (common m σ) σ 0 m = b at *
  cases a
  cases b
  congr

theorem table_prepend (w : Orders n) (f : Heat m) (σ : ℕ) (y t x : ℝ) (r : ℕ) :
    table w (prepend f σ y r) t x = head (column σ y t x r ∘ w) (table w f t x) := by
  funext j i
  cases j using Fin.cases <;> simp [table,prepend]

theorem remove_x (w : Orders (m+1)) {f : Heat m} {σ r : ℕ} {y : ℝ}
    (h : HasLower f σ y r) (t x : ℝ) :
    det (table w (prepend f σ y r) t x) =
      det (head (pureColumn σ y t x r ∘ w) (table w f t x)) := by
  rw [table_prepend]
  let L : (ℕ → ℝ) →ₗ[ℝ] Vec (m+1) :=
    { toFun := fun v => v ∘ w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply triangular σ y t x r ((functional (table w f t x)).comp L)
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  have he : L (column σ y t x i) = table w f t x j := by
    funext k
    exact (hj t x (w k)).symm
  rw [LinearMap.comp_apply,he]
  exact functional_zero _ _

end Gaussian

end
end HeatKernel.FirstFoot
