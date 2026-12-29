/-
Integration of an infinitesimal joint eigencharacter on the whole translation space.
-/
import PolarHeat.OrbitFrequency
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Orbit

variable (A : Orbit V E)

open scoped RealInnerProductSpace
variable [FiniteDimensional ℝ V] {χ : V → ℂ} {a : E}

lemma character (ha : a ∈ A.jointSpace χ) (v : V) :
    A.U v a = Complex.exp ((⟪A.frequency a,v⟫ : ℂ) * I) • a := by
  let b : ℂ := I * (⟪A.frequency a,v⟫ : ℂ)
  let F : ℝ → E := fun t => Complex.exp ((t : ℂ) * (-b)) • A.U (t • v) a
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have he := (((hasDerivAt_id' t).ofReal_comp.mul_const (-b)).cexp).smul (A.line v a t)
    rw [A.eigen_direction ha,map_smul,Complex.ofReal_one,one_mul] at he
    convert! he using 1
    rw [smul_smul,← add_smul,← mul_add,show I * (⟪A.frequency a,v⟫ : ℂ) = b from rfl,
      add_neg_cancel,mul_zero,zero_smul]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  simp only [F,Complex.ofReal_one,one_mul,one_smul,Complex.exp_neg,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,zero_smul,A.zero] at h
  rw [mul_comm _ I]
  exact (inv_smul_eq_iff₀ (Complex.exp_ne_zero b)).mp h

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℝ V] in
lemma split (y : E) :
    ∃ s : Finset (V → ℂ), ∃ a : ∀ χ, A.jointSpace χ, ∑ χ ∈ s, (a χ : E) = y := by
  have h : (⨆ χ, A.jointSpace χ) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute A.symmetric (fun x v _ => A.joint x v)
  have hh : y ∈ ⨆ χ, A.jointSpace χ := by rw [h]; exact Submodule.mem_top
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hh
  exact ⟨s,(Submodule.mem_iSup_finset_iff_exists_sum A.jointSpace y).mp hs⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ E] in
lemma orthogonal {ξ : V → ℂ} (h : χ ≠ ξ) (a : A.jointSpace χ) (b : A.jointSpace ξ) :
    inner ℂ (a : E) (b : E) = 0 :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces A.symmetric h a b

end Orbit
end
end PolarHeat
