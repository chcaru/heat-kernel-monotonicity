/-
A symmetric endomorphism commuting with root-space rotations has every unit vector as an eigenvector.
-/
import PolarHeat.RootScalarRotation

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

theorem plane_eigen (hu : u ∈ M.rootSpace a) (hn : ‖u‖ = 1) :
    D u = ⟪u,D u⟫ • u := by
  have ht := congrArg (fun v => ⟪v,u⟫)
    (M.plane_comm h ha hg hu (hd _ hu) hu (hd _ hu) hc)
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hn,one_pow,mul_one,one_mul,hs (D u) u,real_inner_comm u (D u)] at ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← sq_eq_zero_iff,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    hn,real_inner_smul_right,real_inner_comm u]
  nlinarith

end SymmetricPair
end
end PolarHeat
