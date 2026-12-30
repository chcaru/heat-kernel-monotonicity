/-
Pick a regular tangent vector in every flat by avoiding the finitely many root hyperplanes.
-/
import PolarHeat.RootResolution
import PolarHeat.SimplePeriods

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

variable [FiniteDimensional ℝ T] (i : M.Root F)

include h

/-- There is a vector whose centralizer among the transvections is exactly F. -/
theorem regular : ∃ a ∈ F, ∀ z : T, Commute (M.P z) (M.P a) ↔ z ∈ F := by
  haveI := M.root_finite h
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨a,ha⟩ := ADE.separating (Set.finite_range (M.weight h)) (by
    rintro _ ⟨j,rfl⟩
    exact M.weight_ne h j)
  refine ⟨a,a.2,fun z => ⟨?_,fun hz => h.abelian _ hz _ a.2⟩⟩
  intro hc
  have hz : M.jac a a z = 0 := M.jac_kernel.mpr hc.symm
  have he (j : M.Root F) : (M.joint j.1).starProjection z = 0 := by
    let W := M.joint j.1
    have hm := M.root_eq h j (W.starProjection_apply_mem z) a a
    have ht := M.jac_adjoint a a z (W.starProjection z)
    rw [hz,inner_zero_left,hm,real_inner_smul_right,inner_project] at ht
    have hn := ha _ (Set.mem_range_self j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ht.symm).resolve_left (mul_ne_zero hn hn)))
  have ht := M.projections h z
  rw [Finset.sum_eq_zero (fun j _ => he j),add_zero] at ht
  exact starProjection_eq_self_iff.mp ht.symm

end SymmetricPair
end
end PolarHeat
