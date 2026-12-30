/-
An even-quotient functional extended so that all incompatible tensors vanish.
-/
import PolarHeat.LiftZonalMean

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

theorem extend (h : Chart r f) (s : ℝ) (T : (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ U : (V → ℝ) →ₗ[ℝ] ℝ, (∀ F, Periodic (even f) F → U F = T F) ∧
      ∀ J : Fin (n+1) → ℕ, ¬Aligned J → U (tensor r s f J) = 0 := by
  have H (A : Finset (Fin (n+1) × Fin (n+1))) :
      ∃ U : (V → ℝ) →ₗ[ℝ] ℝ, (∀ F, Periodic (even f) F → U F = T F) ∧
        ∀ i j, (i,j) ∈ A → ∀ J, ¬Even (J i + J j) → U (tensor r s f J) = 0 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨T,by simp,by simp⟩
    | @insert a A _ ih =>
      obtain ⟨b,c⟩ := a
      obtain ⟨U,hu,hv⟩ := ih
      refine ⟨symmetrize U (f b+f c),fun F hp =>
        (symm_periodic _ (sum_mem _ _ _) hp).trans (hu F hp),?_⟩
      intro i j hij J hJ
      rw [symm_zonal h]
      rcases mem_insert.mp hij with h'|h'
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
        rw [(Nat.not_even_iff_odd.mp hJ).neg_one_pow]
        ring
      rw [hv _ _ h' J hJ,mul_zero]
  obtain ⟨U,hp,hv⟩ := H univ
  refine ⟨U,hp,fun J hJ => ?_⟩
  rw [aligned_iff] at hJ
  push Not at hJ
  obtain ⟨i,j,h₁⟩ := hJ
  exact hv _ _ (mem_univ (i,j)) J h₁

end Spheres
end
end PolarHeat.ClassicalType
