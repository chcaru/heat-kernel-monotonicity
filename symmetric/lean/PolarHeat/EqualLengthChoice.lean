/-
Choose vectors of prescribed positive squared length inside a root space.
-/
import PolarHeat.MixedLineSign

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

theorem of_length [FiniteDimensional ℝ T] (hp : 0 < finrank ℝ (M.rootSpace a))
    (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    ∃ u ∈ M.rootSpace a, ‖u‖^2*r = t := by
  let i : Fin (finrank ℝ (M.rootSpace a)) := ⟨0,hp⟩
  let E := stdOrthonormalBasis ℝ (M.rootSpace a)
  let u := (E i : T)
  have hu : u ∈ M.rootSpace a := (E i).property
  have hn : ‖u‖ = 1 := E.orthonormal.1 i
  refine ⟨_,(M.rootSpace _).smul_mem (Real.sqrt (t/r)) hu,?_⟩
  rw [norm_smul,hn,mul_one,Real.norm_of_nonneg (by positivity),
    Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hr.ne']

theorem spin_scale (a : F) (u v : T) (t : ℝ) :
    M.spin a (t • u) v = t • M.spin a u v :=
  (M.swing a v).map_smul t u

theorem scaled_length (t : ℝ) (ht : t^2 = 1) (v : T) : ‖t • v‖^2 = ‖v‖^2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,ht,one_mul]

end SymmetricPair
end
end PolarHeat
