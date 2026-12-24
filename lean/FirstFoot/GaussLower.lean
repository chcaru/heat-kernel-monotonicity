/-
Triangular elimination of the spatial term in a block of confluent columns.
-/
import FirstFoot.GaussKernel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

def lowering (t : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun M := act t 0 M
  map_add' a b := by funext k; simp [act]; ring
  map_smul' r a := by funext k; simp [act]; ring

def pureColumn (σ : ℕ) (y t x : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => moment σ k y t x
  | r+1 => lowering t (pureColumn σ y t x r)

theorem lower_column (σ : ℕ) (y t x : ℝ) (r : ℕ) :
    column σ y t x (r+1) = lowering t (column σ y t x r) + x • column σ y t x r := by
  funext k
  simp [column,lowering,act]

theorem triangular (σ : ℕ) (y t x : ℝ) (r : ℕ) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ i, i < r → L (column σ y t x i) = 0) :
    L (column σ y t x r) = L (pureColumn σ y t x r) := by
  induction r generalizing L with
  | zero => rfl
  | succ r ih =>
    rw [lower_column,map_add,map_smul,h r (by omega),smul_zero,add_zero,pureColumn]
    apply ih (L.comp (lowering t))
    intro i hi
    have hh := h (i+1) (by omega)
    rw [lower_column,map_add,map_smul,h i (by omega),smul_zero,add_zero] at hh
    exact hh

theorem pure_rep (r k : ℕ) {t : ℝ} (ht : 0 < t) :
    Represents (fun σ y x => exp (-(y*x))*pureColumn σ y t x r k) := by
  induction r generalizing k with
  | zero => exact moment_rep k ht
  | succ r ih =>
    have h := ((ih (k-1)).scale k).add ((ih (k+1)).scale (-(2*t)))
    convert h using 1
    funext σ y x
    simp [pureColumn,lowering,act]
    ring

end Gaussian

end
end HeatKernel.FirstFoot
