/-
A face close to a chamber point, with a quantitative bound independent of the point.
-/
import PolarHeat.Chain

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {n : ℕ} {f : Fin (n+1) → V} {x : V}

lemma panels_sorted (hx : x ∈ region (panels f)) :
    Antitone (fun i => ⟪f i,x⟫) := by
  simp [region,panels,Mirror.Holds,Mirror.cut,inner_sub_left] at hx
  exact Fin.antitone_iff_succ_le.mpr fun i => by linarith [hx.2.2 i]

lemma panels_positive (hx : x ∈ region (panels f)) (i) : 0 ≤ ⟪f i,x⟫ :=
  (panels_bounds (show ‖f 0‖ ^ 2 = 2 * (‖f 0‖ ^ 2 / 2) by ring) x hx i).1

def lengthScale (f : Fin (n+1) → V) : ℝ := √(∑ i, 1 / ‖f i‖ ^ 2)

lemma Frame.truncate (h : Frame f) (hs : space f = ⊤) (hx : x ∈ region (panels f))
    (i : Fin (n+1)) : ∃ y : V, (∀ j, i ≤ j → ⟪f j,y⟫ = 0) ∧ ‖y‖ ≤ ‖x‖ ∧
      ‖x-y‖ ≤ lengthScale f * ⟪f i,x⟫ := by
  obtain ⟨y,hy⟩ := h.coordinates fun j => if i ≤ j then 0 else ⟪f j,x⟫
  have H (z : V) : ‖z‖ ^ 2 = ∑ j, ⟪f j,z⟫ / ‖f j‖ ^ 2 * ⟪f j,z⟫ :=
    (real_inner_self_eq_norm_sq _).symm.trans (h.form (by rw [hs]; trivial) _)
  refine ⟨y,fun j hj => by rw [hy,if_pos hj],?_,?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),H,H]
    refine sum_le_sum fun j _ => ?_
    rw [hy]
    split
    · simp only [zero_div,zero_mul]
      exact mul_nonneg (div_nonneg (panels_positive hx _) (h.pos _).le) (panels_positive hx _)
    exact le_rfl
  rw [lengthScale,← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sqrt_nonneg _) (panels_positive hx _)),
    H,mul_pow,sq_sqrt (by positivity),sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [inner_sub_right,hy]
  split
  next hj =>
    rw [sub_zero,show 1 / ‖f j‖ ^ 2 * ⟪f i,x⟫ ^ 2 = ⟪f i,x⟫ / ‖f j‖ ^ 2 * ⟪f i,x⟫ by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (panels_sorted hx hj) (h.pos _).le)
      (panels_sorted hx hj) (panels_positive hx _) (div_nonneg (panels_positive hx _) (h.pos _).le)
  simp only [sub_self,zero_div,zero_mul]
  positivity
end
end PolarHeat
