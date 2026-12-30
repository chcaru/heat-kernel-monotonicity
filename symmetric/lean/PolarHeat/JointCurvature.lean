/-
Simultaneous diagonalization of all mixed Jacobi operators, including the zero space and finiteness of the nonzero joint spectrum.
-/
import PolarHeat.MaximalAbelian
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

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
variable {F : Submodule ℝ T} (h : M.Flat F)

def family (F : Submodule ℝ T) (p : F × F) : T →ₗ[ℝ] T := M.jac p.1 p.2

def joint (χ : F × F → ℝ) : Submodule ℝ T :=
  ⨅ p, Module.End.eigenspace (M.family F p) (χ p)

def Root (F : Submodule ℝ T) :=
  {χ : F × F → ℝ // χ ≠ 0 ∧ M.joint χ ≠ ⊥}

theorem mem_joint {χ : F × F → ℝ} {u : T} :
    u ∈ M.joint χ ↔ ∀ v w : F, M.jac v w u = χ (v,w) • u := by
  simp only [joint,Submodule.mem_iInf,Module.End.mem_eigenspace_iff,family]
  exact Prod.forall

include h

theorem joint_zero : M.joint (F := F) 0 = F := by
  ext v
  rw [M.mem_joint]
  constructor
  · intro hv
    apply h.central v
    intro w hw
    apply Commute.symm
    apply M.jac_kernel.mp
    simpa using hv ⟨w,hw⟩ ⟨w,hw⟩
  intro hv u w
  apply M.inj
  rw [M.P_jac,Ring.lie_def (M.P w) (M.P v),(h.abelian _ w.2 _ hv).eq,sub_self,
    Bracket.zero_left,Pi.zero_apply,zero_smul,map_zero]

theorem family_symm (p : F × F) : (M.family F p).IsSymmetric :=
  M.jac_symmetric (h.abelian _ p.1.2 _ p.2.2)

theorem orthogonal : OrthogonalFamily ℝ (fun χ : F × F → ℝ => ↥(M.joint χ))
    (fun χ => (M.joint χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (M.family_symm h)

theorem resolves [FiniteDimensional ℝ T] : ⨆ χ : F × F → ℝ, M.joint χ = ⊤ := by
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (M.family_symm h)
  intro p q _
  exact M.jac_commute (h.abelian _ p.2.2 _ q.1.2) (h.abelian _ p.1.2 _ q.1.2)
    (h.abelian _ p.2.2 _ q.2.2) (h.abelian _ p.1.2 _ q.2.2)

theorem root_finite [FiniteDimensional ℝ T] : Finite (M.Root F) := by
  choose x hx hn using fun i : M.Root F => exists_mem_ne_zero_of_ne_bot i.2.2
  have hi := (M.orthogonal h).independent.comp (f := fun i : M.Root F => i.1)
    Subtype.val_injective
  exact (hi.linearIndependent _ hx hn).finite

end SymmetricPair
end
end PolarHeat
