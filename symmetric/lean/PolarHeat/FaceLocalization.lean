/-
Separate the moving regular patch from the exponentially small contribution outside it.
-/
import PolarHeat.OffCenter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


def Inner (P : Patch V X) (t ε τ a b L A : ℝ) (x : X) :=
  ⟪P.offset ε x,P.errorGrad (t-ε*t) x⟫ ≤ P.Y (t-ε*t) x ∧
  |P.defect t ε τ a b L x| ≤ A*((ε*τ + ‖P.offset ε x‖^2)*P.Y (t-ε*t) x)

def Outer (P : Patch V X) (t ε τ a b L : ℝ) (x : X) :=
  P.gaussian (ε*t) x * ⟪P.offset ε x,P.errorGrad (t-ε*t) x⟫ ≤ ε*t*P.I t 0 ∧
  P.gaussian (ε*t) x * |P.defect t ε τ a b L x| ≤ ε*t*P.I t 0

lemma envelope (ha : 0 ≤ A) (hb : ∀ x, |P.correction x| ≤ A)
    (ht : 0 < t) (he : 0 < ε) (he' : ε < 1) (hτ : 0 < τ)
    (h : ∀ x, P.Inner t ε τ a b L A x ∨ P.Outer t ε τ a b L x) :
    Envelope P.coords (P.slice t (ε*t)) t ε τ a b L A (P.I t 0) := by
  have hu := mul_pos he ht
  have hv := sub_pos.mpr (mul_lt_of_lt_one_left ht he')
  have h₀ : 0 ≤ P.I t 0 := by rw [zero_I];exact (P.at_zero _ ht).le
  have hp (x) : 0 ≤ (P.slice t (ε*t)).mass x :=
    mul_nonneg (P.positive_gaussian hu _).le (P.cutoff _ hv x)
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [Coordinates.adjust,ContinuousMap.mul_apply,P.correction_eq,abs_mul,
      abs_of_nonneg (hp x)]
    exact mul_le_mul_of_nonneg_right (hb x) (hp x)
  · rw [P.error_radial]
    rcases h x with h|h
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left h.1 (P.positive_gaussian hu x).le) (mul_nonneg hu.le h₀)
    exact le_add_of_nonneg_of_le (hp x) h.1
  · rw [P.error_tangent,abs_mul,abs_of_pos (P.positive_gaussian hu x),P.shift]
    rcases h x with h|h
    · apply le_add_of_le_of_nonneg _ (mul_nonneg hu.le h₀)
      rw [P.mass]
      convert! mul_le_mul_of_nonneg_left h.2 (P.positive_gaussian hu x).le using 1
      unfold offset;ring
    exact le_add_of_nonneg_of_le (mul_nonneg ha
      (add_nonneg (mul_nonneg (mul_pos he hτ).le (hp x)) (mul_nonneg (sq_nonneg _) (hp x)))) h.2

end Patch
end
end PolarHeat.Face
