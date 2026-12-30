/-
The doubled flat cover separates the zero and nonzero branches even for a purely Euclidean translation.
-/
import PolarHeat.DoubleFlatCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

omit [Fintype ι] in
theorem separates (hz : z ≠ 0) (hc : InCell L (mid z)) (hm : InCell (corootSpan R) z) :
    z ∉ doubled R L := by
  intro hh
  have he := (pure hm (doubled_sub hh)).mem
  obtain ⟨a,ha,b,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hh
  have hb := (within L (curved R)ᗮ).smul_mem (2:ℤ) hv
  have h₀ : a ∈ (curved R)ᗮ := (curved R)ᗮ.add_mem_iff_left hb.2 |>.mp he
  have h₁ : a = 0 := inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp h₀ _ (coroots_curved R ha))
  subst a
  have eq : ((2:ℤ) • LinearMap.id : V →ₗ[ℤ] V) v = (2:ℝ) • v := by simp [two_smul]
  rw [zero_add,eq] at hc hz
  have h₂ := hc.2 v hv.1
  rw [mid,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul,
    sub_zero,sub_self,norm_zero] at h₂
  exact hz (by rw [norm_le_zero_iff.mp h₂,smul_zero])

end Bisector
end
end PolarHeat
