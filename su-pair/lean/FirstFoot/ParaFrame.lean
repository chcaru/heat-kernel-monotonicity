/-
Ordered cyclic samples with one repeated endpoint.
-/
import FirstFoot.ZeroFinal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {g : ℝ → ℝ} {u : Fin n → ℝ}

def point (u : Fin n → ℝ) (j : ℕ) :=
  if h : j < n then u ⟨j,h⟩ else u 0 + 2

@[simp] theorem point_val (u : Fin n → ℝ) (j : Fin n) : point u j = u j := by
  simp [point]

@[simp] theorem point_first (u : Fin n → ℝ) : point u 0 = u 0 := by
  simpa using point_val u 0

@[simp] theorem point_end (u : Fin n → ℝ) : point u n = u 0 + 2 := by
  simp [point]

theorem point_continuous (n : ℕ) [NeZero n] (j : ℕ) :
    Continuous (fun u : Fin n → ℝ => point u j) := by
  unfold point
  split_ifs <;> fun_prop

def Frame (g : ℝ → ℝ) (u : Fin n → ℝ) :=
  ∀ j ∈ range n, point u j < point u (j+1) ∧ g (point u j) * g (point u (j+1)) < 0

def Weak (g : ℝ → ℝ) (u : Fin n → ℝ) :=
  ∀ j ∈ range n, point u j ≤ point u (j+1) ∧ g (point u j) * g (point u (j+1)) ≤ 0

def score (g : ℝ → ℝ) (u : Fin n → ℝ) := ∏ i, g (u i)^2

theorem Frame.weak (h : Frame g u) : Weak g u :=
  fun j hj => ⟨(h j hj).1.le,(h j hj).2.le⟩

theorem Frame.positive (h : Frame g u) : 0 < score g u := by
  apply prod_pos
  intro j _
  apply sq_pos_of_ne_zero
  intro he
  have hh := (h j (mem_range.mpr j.isLt)).2
  simp [he] at hh

theorem Weak.ordered (h : Weak g u) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
    point u i ≤ point u j := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j (mem_range.mpr (by omega))).1

theorem Weak.bounds (h : Weak g u) (i : Fin n) : u 0 ≤ u i ∧ u i ≤ u 0 + 2 := by
  simpa using And.intro (h.ordered 0 i (by omega) (by omega)) (h.ordered i n (by omega) le_rfl)

end Parabolic

end
end HeatKernel.FirstFoot
