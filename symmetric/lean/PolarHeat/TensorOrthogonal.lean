/-
Orthogonality and exact tensor norms from mere vanishing of the nonconstant means.
-/
import PolarHeat.DiagonalTensor

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

def Vanishes (r s : ℝ) (f : Fin (n+1) → V) (T : (V → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ J : Fin (n+1) → ℕ, J ≠ 0 → T (tensor r s f J) = 0

@[simp] theorem constants (s r : ℝ) (f : Fin (n+1) → V) :
    tensor r s f 0 = 1 := by
  funext x
  simp [tensor]

theorem Vanishes.gram_formula (h : Vanishes r s f T) (hs : 0 < s)
    (J B : Fin (n+1) → ℕ) :
    T (tensor r s f J * tensor r s f B) = gram s J B * T 1 := by
  suffices H : ∀ u : Finset (Fin (n+1)), ∀ J B, (∀ i ∉ u, B i = 0) →
      T (tensor r s f J * tensor r s f B) = gram s J B * T 1 from
    H univ J B (by simp)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro A C hc
    have hC : C = 0 := funext fun i => hc i (by simp)
    subst C
    rw [constants,mul_one,gram_eq]
    by_cases hA : A = 0
    · subst A; simp [sizeSq,massSq]
    rw [if_neg hA,h _ hA,zero_mul]
  | @insert i u hi ih =>
    intro A C hc
    have hw : ∀ j ∉ u, Function.update C i 0 j = 0 := by
      intro j hj
      by_cases he : j = i
      · subst j; simp
      rw [Function.update_of_ne he,hc j (by simp [he,hj])]
    have hv := tensor_commutes hs T r f A C i
    have he := hv.solve hs (fun k => by
      by_cases hz : k = 0
      · exact Or.inr hz
      left
      have hn : Function.update A i k ≠ Function.update C i 0 :=
        fun h => hz (by simpa using congrFun h i)
      rw [ih _ _ hw,gram_eq,if_neg hn,zero_mul]) (A i) (C i)
    rwa [Function.update_eq_self,Function.update_eq_self,ih _ _ hw,← mul_assoc,gram_update] at he

end Spheres
end
end PolarHeat.ClassicalType
