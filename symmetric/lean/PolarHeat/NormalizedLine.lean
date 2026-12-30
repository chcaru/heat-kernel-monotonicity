/-
Read a coefficient on a long-root line with the common angular normalization.
-/
import PolarHeat.CentralizerLine

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

lemma normalized_line {t : ℝ} (hd : finrank ℝ (M.rootSpace a) = 1)
    (hu : u ∈ M.rootSpace a) (hn : ‖u‖^2*r = 2)
    (hv : v ∈ M.rootSpace a) (he : r * ⟪v,u⟫ = 2*t) : v = t • u := by
  have hz : u ≠ 0 := by intro e;rw [e,norm_zero] at hn;norm_num at hn
  obtain ⟨l,rfl⟩ := M.root_line hd hu hz hv
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,mul_comm r, mul_assoc,hn] at he
  rw [show l = t by linarith]

end SymmetricPair
end
end PolarHeat
