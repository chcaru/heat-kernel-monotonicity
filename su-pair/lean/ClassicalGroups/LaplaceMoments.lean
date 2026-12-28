/-
Differentiating an exponential tilt. Exponential moments absorb all powers locally.
-/
import ClassicalGroups.Factorization

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

variable {ι : Type}

def term (w X : ι → ℝ) (k : ℕ) (z : ℝ) (i : ι) := w i * X i ^ k * exp (z*X i)
def moment (w X : ι → ℝ) (k : ℕ) (z : ℝ) := ∑' i, term w X k z i
def AllTilts (w X : ι → ℝ) := ∀ z, Summable (fun i => w i * exp (z*X i))

variable {w X : ι → ℝ} (h : AllTilts w X)
include h

theorem AllTilts.bound (k : ℕ) (z : ℝ) :
    ∃ g : ι → ℝ, Summable g ∧ ∀ i, ∀ y ∈ Set.Ioo (z-1) (z+1), ‖term w X k y i‖ ≤ g i := by
  refine ⟨_,(((h (z-2)).norm.add (h (z+2)).norm).mul_left (k.factorial:ℝ)),?_⟩
  intro i y hy
  have hp : |X i|^k ≤ (k.factorial:ℝ) * exp |X i| := by
    rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp
      (pow_div_factorial_le_exp _ (abs_nonneg _) k)
  have he : exp |X i| * exp (y * X i) ≤ exp ((z-2)*X i)+exp ((z+2)*X i) := by
    rw [← exp_add]
    rcases le_total 0 (X i) with hx|hx
    · apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [abs_of_nonneg hx,exp_le_exp]
      nlinarith [hy.2]
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [abs_of_nonpos hx,exp_le_exp]
    nlinarith [hy.1]
  simp only [term,norm_mul,Real.norm_eq_abs,abs_pow,abs_of_pos (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (k.factorial:ℝ) * |w i| by positivity),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ |w i| * exp (y * X i) by positivity)]

theorem AllTilts.sum (k : ℕ) (z : ℝ) : Summable (term w X k z) := by
  obtain ⟨_,hg,he⟩ := h.bound k z
  exact hg.of_norm_bounded fun i => he i z ⟨by linarith,by linarith⟩

theorem AllTilts.deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (moment w X k) (moment w X (k+1) z) z := by
  obtain ⟨_,hg,he⟩ := h.bound (k+1) z
  have hz : z ∈ Set.Ioo (z-1) (z+1) := ⟨by linarith,by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun i y => term w X k y i)
    (g' := fun i y => term w X (k+1) y i) hg isOpen_Ioo isPreconnected_Ioo ?_ he hz (h.sum k z) hz
  intro i y _
  refine ((((hasDerivAt_id' y).mul_const (X i)).exp).const_mul (w i * X i^k)).congr_deriv ?_
  unfold term
  ring

theorem AllTilts.smooth (k : ℕ) : ContDiff ℝ ∞ (moment w X k) := by
  rw [contDiff_infty]
  intro r
  induction r generalizing k with
  | zero => exact contDiff_zero.mpr (show Differentiable ℝ _ from
      fun z => (h.deriv k z).differentiableAt).continuous
  | succ r ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,show _root_.deriv (moment w X k) =
      moment w X (k+1) from funext fun z => (h.deriv k z).deriv]
    exact ⟨fun z => (h.deriv k z).differentiableAt,by simp,ih _⟩
end
end HeatKernel.FirstFoot.Ensemble
