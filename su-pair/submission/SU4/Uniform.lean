/-
Local uniform convergence on an open strip. At the end we return to
the smaller closed rectangle and sum the sharper weighted estimate.
-/
import SU4.Major

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay


def zone : Set ℝ := Set.Ioo (-1.1) 1.1
def remU (v s : ℝ) := ∑' k : ℕ, rawBand (k+3) v s
def remV (v s : ℝ) := ∑' k : ℕ, bendBand (k+3) v s
def remW (v s : ℝ) := ∑' k : ℕ, varyBand (k+3) v s

variable {v : ℝ}

theorem strip_sum : Summable (fun k : ℕ => reserve (4/5) (k+3)) :=
  (summable_nat_add_iff 3).mpr summable_reserve

theorem sum_raw (hv : v ∈ zone) (s : ℝ) : Summable (fun k : ℕ => rawBand (k+3) v s) := by
  obtain ⟨h₁,h₂⟩ := in_strip hv
  exact .of_norm_bounded strip_sum fun k => by
    rw [norm_eq_abs]
    exact raw_cost (by omega) h₁ h₂ _

theorem rem_space (hv : v ∈ zone) (s : ℝ) :
    HasDerivAt (remU v) (remV v s) s := by
  obtain ⟨h₁,h₂⟩ := in_strip hv
  apply hasDerivAt_tsum (g := fun k => rawBand (k+3) v) (g' := fun k => bendBand (k+3) v)
    (strip_sum.mul_left 13.2) _ _ (sum_raw hv 0)
  · exact fun _ _ => HasDerivAt.fun_sum (fun d _ => d.raw_space _ _)
  · intro k y
    rw [norm_eq_abs]
    exact bend_cost (by omega) h₁ h₂ y

theorem band_param (k : ℕ) (v s : ℝ) :
    HasDerivAt (fun x => rawBand (k+3) x s) (varyBand (k+3) v s * v^4) v := by
  rw [varyBand,sum_mul]
  exact HasDerivAt.fun_sum fun d hd => d.raw_param (by rw [(mem_shell _ _).mp hd]; omega) _ _

theorem rem_param (hv : v ∈ zone) (s : ℝ) :
    HasDerivAt (fun x => remU x s) (remW v s * v^4) v := by
  have h0 : (0:ℝ) ∈ zone := by norm_num [zone]
  rw [remW,← tsum_mul_right]
  apply hasDerivAt_tsum_of_isPreconnected (g := fun k x => rawBand (k+3) x s)
    (g' := fun k x => varyBand (k+3) x s * x^4)
    ((strip_sum.mul_left 84).mul_right (1.1^4)) isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => band_param k y s) _ h0 (sum_raw h0 s) hv
  intro k y hy
  obtain ⟨h₁,h₂⟩ := in_strip hy
  rw [norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul (vary_cost (by omega) h₁ h₂ s)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr hy).le 4) (by positivity)
    (mul_nonneg (by norm_num) (reserve_nn (by norm_num) _))

theorem rem_joint : ContinuousOn (fun z : ℝ × ℝ => remV z.1 z.2) (zone ×ˢ Set.univ) := by
  have hc (k : ℕ) : Continuous (fun z : ℝ × ℝ => bendBand (k+3) z.1 z.2) := by
    unfold bendBand
    exact continuous_finsetSum _ (fun d _ => d.bend_cont)
  refine continuousOn_tsum (f := fun (k : ℕ) (z : ℝ × ℝ) => bendBand (k+3) z.1 z.2)
    (s := zone ×ˢ Set.univ) (fun k => (hc k).continuousOn) (strip_sum.mul_left 13.2) ?_
  intro k z hz
  obtain ⟨h₁,h₂⟩ := in_strip hz.1
  rw [norm_eq_abs]
  exact bend_cost (by omega) h₁ h₂ _

theorem strip_mem (hv : v ∈ Set.Icc 0 1) : v ∈ zone :=
  ⟨lt_of_lt_of_le (by norm_num) hv.1,lt_of_le_of_lt hv.2 (by norm_num)⟩

lemma sum_cost {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ k, |f k| ≤ c * budget (k+3)) : |∑' k, f k| < c * (6/10^5) := by
  have hs := ((summable_nat_add_iff 3).mpr summable_budget).mul_left c
  have hf : Summable f := .of_norm_bounded hs fun n => by rw [norm_eq_abs]; exact h n
  calc
    _ ≤ ∑' k, |f k| := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' k, c * budget (k+3) := hf.abs.tsum_le_tsum h hs
    _ < _ := by rw [tsum_mul_left]; exact mul_lt_mul_of_pos_left tail_budget hc

theorem rem_cost (hv : v ∈ Set.Icc 0 1) (s : ℝ) :
    |remU v s| < 0.00006 ∧ |remV v s| < 0.0008 ∧ |remW v s| < 0.006 := by
  have h : q*|v| ≤ q := by
    rw [abs_of_nonneg hv.1]
    exact mul_le_of_le_one_right q_pos.le hv.2
  have a : |remU v s| < 1*(6/10^5) := by
    apply sum_cost (by norm_num)
    intro k
    rw [one_mul]
    exact raw_cost (by omega) le_rfl h s
  have b : |remV v s| < 13.2*(6/10^5) :=
    sum_cost (by norm_num) fun k => bend_cost (by omega) le_rfl h s
  have c : |remW v s| < 84*(6/10^5) :=
    sum_cost (by norm_num) fun k => vary_cost (by omega) le_rfl h s
  exact ⟨by linarith, by linarith, by linarith⟩

end
end HeatKernel.FirstFoot.Witness
