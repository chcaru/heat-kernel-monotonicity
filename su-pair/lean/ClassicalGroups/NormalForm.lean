/-
Definite signs on the two full normal summands with no mixed term.
-/
import ClassicalGroups.Slopes

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

def Normal [FiniteDimensional ℂ E] {T : Anti E} (f : group T → ℝ) (P : group T) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ X : Op E, ∀ hx : X ∈ T.lie, ∀ Y : Op E, ∀ hy : Y ∈ T.lie,
      along hx (along hy f) P =
        b * traceForm ((1-B P) * X * (1-B P)) Y - a * traceForm (B P * X * B P) Y

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {P : M.El} {f : Coord M.r → ℝ}

theorem normal (hp : P * P = 1) (hf : Profile f)
    (hd : ∀ i, 0 < dir f i (M.x P)) : Normal (M.value f) P := by
  obtain ⟨m,F,hF,e⟩ := hf
  let C := coef (M.adjusted m F) (listS m P)
  have hc (i) : 0 < C (M.x P i) := by
    rw [show C _ = _ from M.coef_id (hF.differentiable (by norm_num)) e _ i]
    exact half_pos (hd i)
  have h1 : M.multi P ≠ 0 → 0 < C 1 := by
    intro h
    obtain ⟨i,he⟩ := M.plus_slope hp h
    simpa only [he] using hc i
  have h0 : M.multi P ≠ M.r → 0 < C 0 := by
    intro h
    obtain ⟨i,he⟩ := M.minus_slope hp h
    simpa only [he] using hc i
  let a := if M.multi P = 0 then 1 else C 1
  let b := if M.multi P = M.r then 1 else C 0
  have ha : 0 < a := by unfold a; split <;> first | exact one_pos | exact h1 ‹_›
  have hb : 0 < b := by unfold b; split <;> first | exact one_pos | exact h0 ‹_›
  refine ⟨a,b,ha,hb,fun X hx Y hy => ?_⟩
  rw [← M.on_group e,mixed_coef hp hx hy (M.adjusted_smooth hF)]
  congr 1
  · by_cases h : M.multi P = M.r
    · rw [(positive_space hp).other.zero_block (M.minus_empty hp h) hx]
      simp [traceForm]
    · rw [show b = C 0 by simp [b,h]]
  · by_cases h : M.multi P = 0
    · rw [(positive_space hp).zero_block (M.plus_empty hp h) hx]
      simp [traceForm]
    · rw [show a = C 1 by simp [a,h]]

theorem normal_heat (hp : P * P = 1) {t : ℝ} (ht : 0 < t) : Normal (M.heat t 1) P :=
  M.normal hp (radial_profile _ ht) fun i =>
    (M.G.slope_pos _ ht).trans_le (M.G.dir_lower ht (coords_mem _).1 i)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
