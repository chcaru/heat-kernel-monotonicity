/-
Scalar bounds for the weighted residual and both contributions to its first derivative.
-/
import PolarHeat.FaceAnnulus

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

lemma bound_error {A B c M u r z : ℝ} (hu : 0 < u) (hm : 1 ≤ M)
    (ha : 0 ≤ A) (hb : 1/2 ≤ B) (hc : 0 ≤ c)
    (hr : |r| ≤ M) (hz : |z| ≤ M) (he : z = 0 ∨ A ≤ u^3) :
    |A * (z/u - u^2*c*r)| ≤ 2*M*u^2*(A*B*c + 1) := by
  have h₀ : 0 ≤ M := by linarith
  have hh : |A*(z/u)| ≤ u^2*M := by
    rcases he with he|he
    · rw [he,zero_div,mul_zero,abs_zero]
      positivity
    rw [abs_mul,abs_div,abs_of_pos hu,abs_of_nonneg ha]
    exact (mul_le_mul he (div_le_div_of_nonneg_right hz hu.le)
      (by positivity) (by positivity)).trans_eq (by field_simp)
  have hk : A * c ≤ 2 * (A*B*c) := by
    have hb' : 1 ≤ 2*B := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hb' (mul_nonneg ha hc)]
  rw [mul_sub]
  refine (abs_sub _ _).trans (add_le_add hh (show |A * (u^2*c*r)| ≤ A * (u^2*c*M) from ?_) |>.trans ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ u^2*c by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by positivity)) ha
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ u^2*M by positivity),
    show 0 ≤ u^2*M by positivity]

lemma rate_error {A B c M u t z w : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ht : t ≤ 1) (hm : 1 ≤ M) (hc : 0 ≤ c)
    (ha : |A| ≤ 2*M*u^2*c) (hb : |B| ≤ 2*M*u^2*c)
    (hz : |z| ≤ M) (hw : |w| ≤ M) :
    |A| ≤ 6*M^2*t*c ∧ |z/t*A+(w/u*A+B)| ≤ 6*M^2*t*c := by
  have h₀ : 0 < M := by linarith
  have ht' := hu.trans_le hut
  have he : 2*M*u^2*c ≤ 2*M^2*t*c := by
    have hu' : u^2 ≤ t := by nlinarith
    have hm' : M ≤ M^2 := by nlinarith
    gcongr
  have hf (v r : ℝ) (hv : u ≤ v) (hr : |r| ≤ M) : |r/v*A| ≤ 2*M^2*t*c := by
    rw [abs_mul,abs_div,abs_of_pos (hu.trans_le hv)]
    calc
      _ ≤ M/u*(2*M*u^2*c) := by gcongr
      _ = 2*M^2*u*c := by field_simp
      _ ≤ _ := by gcongr
  have h : 0 ≤ 2*M^2*t*c := by positivity
  exact ⟨by linarith, (abs_add_le _ _).trans ((add_le_add (hf t z hut hz)
    ((abs_add_le _ _).trans (add_le_add (hf u w le_rfl hw) (hb.trans he)))).trans_eq (by ring))⟩
end
end PolarHeat.Stratum
