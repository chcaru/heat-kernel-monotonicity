/-
A one-parameter rotation family can be transported by any product of translations.
-/
import PolarHeat.CartanWords

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

variable {L}

lemma Word.transport (h : L.Word A) (hB : ∀ t, L.Word (flow B t))
    {E : Op H} (he : A * B * star A = E) (t : ℝ) : L.Word (flow E t) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Op H)
  have hc : SemiconjBy A B E := by
    rw [SemiconjBy,← he,mul_assoc _ (star A),h.mem.1,mul_one]
  have hg : SemiconjBy A (t • B) (t • E) := by
    rw [SemiconjBy,mul_smul_comm,smul_mul_assoc,hc.eq]
  have hw := (h.mul (hB t)).mul h.inv
  rwa [flow,hg.exp_right.eq,mul_assoc,h.mem.2,mul_one] at hw

theorem word_triangle {E : Op H} (ha : Skew A)
    (h : ∀ t, L.Word (flow A t)) (g : ∀ t, L.Word (flow B t))
    (he : ⁅A,B⁆ = E) (hf : ⁅A,E⁆ = -B) (t : ℝ) : L.Word (flow E t) := by
  refine (h (Real.pi/2)).transport g ?_ t
  rw [ha.flow_star,plane (r := 1) (C := E) (by rw [he,one_smul]) (by rw [hf,one_smul]),
    mul_one,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_smul,one_smul,zero_add]

end System

end CartanMatrix
end
end PolarHeat
