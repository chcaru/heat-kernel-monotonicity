/-
The compact stabilizer, its one-parameter subgroups and inversion of the odd tangent embedding.
-/
import PolarHeat.MatrixSymmetricPair

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

theorem K_compact : IsCompact M.K :=
  M.compact.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem K_one : 1 ∈ M.K := ⟨M.one,rfl⟩

theorem K_mul (hu : U ∈ M.K) (hv : V ∈ M.K) : U * V ∈ M.K :=
  ⟨M.mul hu.1 hv.1,by rw [mul_apply_eq_comp,hv.2,hu.2]⟩

theorem K_inv (hu : U ∈ M.K) : star U ∈ M.K := by
  refine ⟨M.inv hu.1,?_⟩
  calc
    star U M.o = star U (U M.o) := by rw [hu.2]
    _ = (star U * U) M.o := rfl
    _ = M.o := by rw [(M.unitary hu.1).2]; rfl

theorem flow_fixed {x : H} (ha : A x = 0) (t : ℝ) : flow A t x = x := by
  have hd (s : ℝ) : HasDerivAt (fun t => flow A t x) 0 s := by
    have he := (tangent A s).clm_apply (hasDerivAt_const s x)
    simpa [mul_apply_eq_comp,ha] using he
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa using he

theorem K_path (ha : A ∈ M.k) (t : ℝ) : flow A t ∈ M.K :=
  ⟨M.path ha.1 t,flow_fixed ha.2 t⟩

theorem inverse_flow (ha : A ∈ M.g) (t : ℝ) : star (flow A t) = flow A (-t) := by
  exact left_inv_eq_right_inv (M.unitary (M.path ha t)).2 (reverse A t)

def project : (H →L[ℝ] H) →L[ℝ] T :=
  (M.P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr M.inj)).choose.toContinuousLinearMap

theorem project_P (v : T) : M.project (M.P v) = v :=
  DFunLike.congr_fun (M.P.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.inj)).choose_spec v

theorem P_project (ha : A ∈ M.g) (hs : M.S*A = -(A*M.S)) : M.P (M.project A) = A := by
  obtain ⟨v,rfl⟩ := M.odd ha hs
  rw [M.project_P]

end SymmetricPair
end
end PolarHeat
