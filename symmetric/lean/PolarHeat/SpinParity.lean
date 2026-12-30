/-
Parametrization of signed half-frequencies and the parity condition for a half-spin extension.
-/
import PolarHeat.MixedCandidates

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

variable {p q : Finset (Fin (n+1))}

def signedSpin (r : ℝ) (f : Fin (n+1) → V) (p : Finset (Fin (n+1))) :=
  spinor r f - ∑ i ∈ p,rescale r (f i)

def selected (p : Finset (Fin (n+1))) := #p % 2 = (n+1)/2 % 2

def halfCost (n : ℕ) (r s l m : ℝ) := halfPrice n m (s+2*l)/r

namespace Chart
variable (h : Chart r f)
include h

lemma signs (p : Finset (Fin (n+1))) (i) : ⟪signedSpin r f p,f i⟫ =
    if i ∈ p then -(1/2) else 1/2 := by
  simp [signedSpin,inner_sub_left,h.spin_value,sum_inner,h.dual]
  split <;> norm_num

lemma signed_mag (p : Finset (Fin (n+1))) : magnitude f (signedSpin r f p) = fun _ => 1/2 := by
  ext1 i
  rw [magnitude,h.signs]
  split <;> norm_num

lemma spin_witness (hx : ∀ i, magnitude f x i = 1/2) :
    ∃ p, x = signedSpin r f p := by
  refine ⟨univ.filter fun i => ⟪x,f i⟫ = -(1/2),h.coordinate_ext fun i => ?_⟩
  simp only [h.signs,mem_filter,mem_univ,true_and]
  have he : |⟪x,f i⟫| = |1/2| := by rw [← magnitude,hx];norm_num
  rcases eq_or_eq_neg_of_abs_eq he with h₁|h₁ <;> rw [h₁] <;> norm_num

lemma signed_inj : Function.Injective (signedSpin r f) := by
  intro a b hab
  ext i
  have he := h.signs a i
  rw [hab,h.signs] at he
  split_ifs at he <;> first | norm_num at he;done | tauto

lemma signed_even (p : Finset (Fin (n+1))) : integerOn (even f) (signedSpin r f p) := by
  apply h.on_even.mpr
  right
  apply on_cube.mpr
  intro i
  exact ⟨if i ∈ p then -1 else 0,by rw [inner_sub_left,h.signs,h.spin_value];split <;> norm_num⟩

lemma signed_nonzero (p : Finset (Fin (n+1))) : signedSpin r f p ≠ 0 := by
  intro he
  have ht := h.signs p 0
  rw [he,inner_zero_left] at ht
  split at ht <;> norm_num at ht

lemma signed_dot (p : Finset (Fin (n+1))) :
    ⟪signedSpin r f p,halfSum f⟫ = (((n:ℝ)+1)/2-#p)/2 := by
  have he (i) : ⟪signedSpin r f p,f i⟫ = 1/2 - if i ∈ p then 1 else 0 := by
    rw [h.signs];split <;> norm_num
  simp [halfSum,real_inner_smul_right,inner_sum,he,sum_sub_distrib]
  ring

end Chart

end
end PolarHeat.ClassicalType
