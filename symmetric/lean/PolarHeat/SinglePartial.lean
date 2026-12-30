/-
One-coordinate differentiation of an arbitrary sum of scalar functions.
-/
import PolarHeat.FullGradient
import PolarHeat.MixedPolynomial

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

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Full

variable {P : ℝ → ℝ} {a : ℝ}

lemma partial_sum (h : Chart r f) (i)
    (hd : HasDerivAt P a (entry r f x i)) :
    HasDerivAt (fun u : ℝ => ∑ j,P (entry r f (x+u • f i) j)) a 0 := by
  have hu (j) (_ : j ∈ univ) :
      HasDerivAt (fun u : ℝ => P (entry r f (x+u • f i) j)) (if j=i then a else 0) 0 := by
    have he (u : ℝ) : entry r f (x+u • f i) j = entry r f x j + u * (if j=i then 1 else 0) := by
      simp [entry,inner_add_right,real_inner_smul_right,h.dual]
    by_cases e : j = i
    · subst j
      have ht := hd.scomp_of_eq (0:ℝ)
        ((hasDerivAt_id' (0:ℝ)).const_add (entry r f x i)) (by simp)
      simpa only [he,ite_true,mul_one,Function.comp_def,smul_eq_mul,one_mul] using ht
    simp only [he,if_neg e,mul_zero,add_zero]
    exact hasDerivAt_const _ _
  have hh := HasDerivAt.sum hu
  simp at hh
  convert! hh using 1
  ext1 u;rw [Finset.sum_apply]

def single (r : ℝ) (f : Fin (n+1) → V) (x : V) (i) :=
  -(2*π*sin (2*π*entry r f x i))

lemma mixed_partial (h : Chart r f) (i) (x : V) :
    HasDerivAt (fun u : ℝ => mixedSum r f (x+u • f i))
      (single r f x i * ((∑ j,cosine r f x j)-cosine r f x i)) 0 := by
  have he : HasDerivAt (fun y => cos (2*π*y)) (single r f x i) (entry r f x i) := by
    convert! ((hasDerivAt_id' _).const_mul (2*π)).cos using 1
    unfold single;ring
  have ht := (((partial_sum h _ he).pow 2).sub (partial_sum h i (he.pow 2))).div_const 2
  convert! ht using 1
  · ext1 u
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm,mixed_poly]
    rfl
  · simp only [cosine,zero_smul,add_zero]
    norm_num
    ring

end Full

end
end PolarHeat.ClassicalType
