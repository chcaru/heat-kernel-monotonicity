/-
A real scalar on the full short-root space, including in dimension two.
-/
import PolarHeat.RootScalarEigen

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

variable {D : T →L[ℝ] T} (h : M.Flat F) (ha : a ≠ 0) (hg : M.Missing (a+a))
    (hd : ∀ w ∈ M.rootSpace a, D w ∈ M.rootSpace a)
    (hc : ∀ A, M.Centralizer F A → ∀ w, M.ad A (D w) = D (M.ad A w))
    (hs : ∀ u v, ⟪D u,v⟫ = ⟪u,D v⟫)
include h ha hg hd hc hs

theorem plane_scalar [FiniteDimensional ℝ T] (hp : 0 < finrank ℝ (M.rootSpace a)) :
    ∃ t : ℝ, ∀ v ∈ M.rootSpace a, D v = t • v := by
  let i : Fin (finrank ℝ (M.rootSpace a)) := ⟨0,hp⟩
  let E := stdOrthonormalBasis ℝ (M.rootSpace a)
  let u := (E i : T)
  have hu : u ∈ M.rootSpace a := (E i).property
  have hn : ‖u‖ = 1 := E.orthonormal.1 i
  let t := ⟪u,D u⟫
  have he : D u = t • u := M.plane_eigen h ha hg hd hc hs hu hn
  refine ⟨t,fun v hv => ?_⟩
  have hh := M.plane_comm h ha hg hu hv hu (hd _ hu) hc
  rw [he,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,
    mul_one,one_smul,smul_smul,mul_comm ⟪v,u⟫] at hh
  exact (sub_left_inj.mp hh).symm

end SymmetricPair
end
end PolarHeat
