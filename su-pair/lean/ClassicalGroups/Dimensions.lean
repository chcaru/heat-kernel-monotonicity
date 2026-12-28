/-
Dimensions of the defining plus/minus spaces and of both normal blocks.
-/
import ClassicalGroups.BlockTrace

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {P : M.El}

def blockDim (k e : ℕ) : ℕ :=
  if M.G = .compactSp then k * (2*k + 1) else (2*k + e).choose 2

theorem dimension {A : Op E} (h : Projection M.T A) {k e : ℕ}
    (he : e ≤ M.G.extra) (ha : tr A = ((2*k + e : ℕ) : ℂ)) :
    Module.finrank ℝ h.space = M.blockDim k e := by
  have hh := h.dim_eq
  rw [ha,M.kind] at hh
  suffices ((Module.finrank ℝ h.space : ℕ) : ℂ) = (M.blockDim k e : ℂ) by exact_mod_cast this
  by_cases hg : M.G = .compactSp
  · have h0 : e = 0 := by simpa [hg,extra] using he
    simp only [blockDim,hg,if_true,h0] at hh ⊢
    push_cast at hh ⊢
    linear_combination hh/2
  · simp only [blockDim,hg,if_false,Nat.cast_choose_two] at hh ⊢
    linear_combination hh/2

theorem plus_dim (hp : P * P = 1) :
    Module.finrank ℝ (positive_space hp).space = M.blockDim (M.multi P) M.G.extra :=
  M.dimension _ le_rfl (M.trace_plus hp)

theorem minus_dim (hp : P * P = 1) :
    Module.finrank ℝ (positive_space hp).other.space = M.blockDim (M.r - M.multi P) 0 :=
  M.dimension _ (Nat.zero_le _) (by rw [M.trace_minus hp,add_zero])

theorem defining_dim (hp : P * P = 1) :
    Module.finrank ℂ (LinearMap.range (B P).toLinearMap) = 2*M.multi P + M.G.extra ∧
    Module.finrank ℂ (LinearMap.range (1-B P).toLinearMap) = 2*(M.r-M.multi P) := by
  constructor
  · exact_mod_cast (positive_space hp).finrank.trans (M.trace_plus hp)
  · exact_mod_cast (positive_space hp).other.finrank.trans (M.trace_minus hp)

omit [FiniteDimensional ℂ E] in
theorem block_empty {e : ℕ} (he : e ≤ 1) : M.blockDim 0 e = 0 := by
  rw [blockDim]
  split
  · simp
  · simp [Nat.choose_eq_zero_of_lt (show e < 2 by omega)]

theorem plus_empty (hp : P * P = 1) (he : M.multi P = 0) :
    Module.finrank ℝ (positive_space hp).space = 0 := by
  rw [M.plus_dim hp,he,M.block_empty (extra_le _)]

theorem minus_empty (hp : P * P = 1) (he : M.multi P = M.r) :
    Module.finrank ℝ (positive_space hp).other.space = 0 := by
  rw [M.minus_dim hp,he,Nat.sub_self,M.block_empty (by decide : 0 ≤ 1)]
end Model

end Polar
end
end HeatKernel.ClassicalGroups
