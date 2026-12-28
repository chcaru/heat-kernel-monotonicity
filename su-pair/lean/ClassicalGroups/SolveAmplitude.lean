/-
Solve on a fixed interval by monotonicity and the intermediate value theorem.
-/
import ClassicalGroups.Amplitude

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

namespace Model.Strip

variable {a : Bool} {f : Plane → ℝ} {M : Model f a} {δ : ℝ} (h : M.Strip δ)


theorem continuous (h : M.Strip δ) (hs : |s| ≤ δ) :
    ContinuousOn (M.L s) (Set.Icc (-δ) δ) :=
  fun x hx => (h.good s x hs (abs_le.mpr hx)).2.2.2.1.continuousAt.continuousWithinAt

theorem mono (h : M.Strip δ) (hs : |s| ≤ δ) : StrictMonoOn (M.L s) (Set.Icc (-δ) δ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.continuous hs)
  rw [interior_Icc]
  intro x hx
  have he := h.good s x hs (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  exact he.2.2.2.1.deriv.trans_gt he.2.2.1

theorem exists_coord (h : M.Strip δ) (hs : |s| ≤ δ) (ht : |target a s| < δ*(M.v 0 / 2)) :
    ∃ r : ℝ, |r| < δ ∧ M.L s r = target a s := by
  have hl := h.lower s (-δ) hs (by simp [abs_of_pos h.pos])
  have hr := h.lower s δ hs (abs_of_pos h.pos).le
  have he : target a s ∈ Set.Ioo (M.L s (-δ)) (M.L s δ) := by
    rw [L,L]
    exact ⟨(by linarith [mul_le_mul_of_nonneg_left hl h.pos.le,(abs_lt.mp ht).1]),
      (abs_lt.mp ht).2.trans_le (mul_le_mul_of_nonneg_left hr h.pos.le)⟩
  obtain ⟨r,h1,h2⟩ := intermediate_value_Ioo (by linarith [h.pos]) (h.continuous hs) he
  exact ⟨r,abs_lt.mpr h1,h2⟩

open Classical in
def solve (M : Model f a) (δ s : ℝ) :=
  if hh : ∃ r : ℝ, |r| < δ ∧ M.L s r = target a s then hh.choose else 0

theorem solution (h : M.Strip δ) :
    ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ δ ∧ |solve M δ s| < δ ∧ M.L s (solve M δ s) = target a s := by
  have hh := Metric.tendsto_nhds.mp (target_cont a) (δ*(M.v 0 / 2)) (mul_pos h.pos (half_pos M.hv))
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos h.pos) h.pos,hh] with s hs he
  have hs' := (abs_lt.mpr hs).le
  rw [Real.dist_eq,sub_zero] at he
  have ha := h.exists_coord hs' he
  rw [solve,dif_pos ha]
  exact ⟨hs',ha.choose_spec⟩

end Model.Strip
end
end HeatKernel.FirstFoot.Branches
