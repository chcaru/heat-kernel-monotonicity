/-
Transfer a linear endpoint slope and a linear upper bound for its
loss into a quantitative triangular region of strict increase.
The same argument works for a single function or a scaled family.
-/
import CommonRay.Strip

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}

def Terminal (d : ℕ) {ι : Type} (F : ι → SU (d+2) → ℝ) (w : ι → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝[<] (projection d),
    y ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < 1-B*(projection d-y) ∧ ∀ i : ι,
      ∀ r ∈ Set.Icc (1-B*(projection d-y)) 1,
        c*(projection d-y)*w i ≤ deriv (fun s => F i (onAxis d y s)) r

theorem triangular (hd : 2 ≤ d) (hw : ∀ i, 0 < w i)
    {l A M : ℝ} (hl : l ∈ Set.Ioo (0:ℝ) 1) (hA : 0 < A) (hM : 0 ≤ M)
    (he : ∀ᶠ y in 𝓝[<] (projection d), ∀ i, ∀ r ∈ Set.Icc l 1,
      (A*(projection d-y) - M*(1-r))*w i ≤ deriv (fun s => F i (onAxis d y s)) r) :
    Terminal d F w := by
  let B := (A/2)/(1+M)
  have hB : 0 < B := div_pos (half_pos hA) (by positivity)
  have hh : M*B ≤ A/2 :=
    (mul_le_mul_of_nonneg_right (show M ≤ 1+M by linarith) hB.le).trans_eq
      (by unfold B; field_simp)
  have hc : Continuous (fun y => 1-B*(projection d-y)) := by fun_prop
  have h0 : l < 1-B*(projection d-projection d) := by simpa using hl.2
  have hs := (hc.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio (projection d)))
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  refine ⟨_,half_pos hA,B,hB,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hp,he,hs] with y hy hey hs'
  have hu : l < 1-B*(projection d-y) := hs'
  refine ⟨⟨hy.1,hy.2.trans (by linarith)⟩,hl.1.trans hu,fun i r hr =>
    le_trans (mul_le_mul_of_nonneg_right ?_ (hw i).le) (hey i r ⟨hu.le.trans hr.1,hr.2⟩)⟩
  have ht : 1-r ≤ B*(projection d-y) := by linarith [hr.1]
  have hq := mul_le_mul_of_nonneg_left ht hM
  rw [← mul_assoc] at hq
  linarith [hq.trans (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hy.2.le))]

end
end HeatKernel.FirstFoot.CommonRay
