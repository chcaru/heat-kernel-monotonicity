/-
Resolve the tangent trace into one maximal flat and its joint root spaces.
-/
import PolarHeat.RootResolution
import PolarHeat.MetricTrace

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

open Geometry

def orthoVector (S : Submodule ℝ T) (i : Fin (finrank ℝ S)) : T :=
  (stdOrthonormalBasis ℝ S i : S)

lemma ortho_mem (S : Submodule ℝ T) (i : Fin (finrank ℝ S)) : orthoVector S i ∈ S :=
  (stdOrthonormalBasis ℝ S i).2

lemma ortho_norm (S : Submodule ℝ T) (i : Fin (finrank ℝ S)) : ‖orthoVector S i‖ = 1 :=
  (stdOrthonormalBasis ℝ S).norm_eq_one i

lemma sum_ortho (S : Submodule ℝ T) (x : T) :
    ∑ i, ⟪orthoVector S i,x⟫ • orthoVector S i = S.starProjection x := by
  have hh := congrArg S.subtype
    ((stdOrthonormalBasis ℝ S).sum_repr' (S.orthogonalProjectionOnto x))
  rw [map_sum] at hh
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hh
  have he : ⟪orthoVector S i,x⟫ = ⟪orthoVector S i,S.starProjection x⟫ := by
    rw [← S.inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr (ortho_mem S i)]
  rw [map_smul,he]
  rfl

abbrev TraceIndex (M : SymmetricPair T H) (F : Submodule ℝ T) :=
  Fin (finrank ℝ F) ⊕ (Σ i : M.Root F, Fin (finrank ℝ (M.joint i.1)))

def traceVector (F : Submodule ℝ T) : M.TraceIndex F → T :=
  Sum.elim (orthoVector F) (fun p => orthoVector (M.joint p.1.1) p.2)

include h
theorem trace_family [Fintype (M.Root F)] : Resolves (innerSL ℝ) (M.traceVector F) := by
  intro v
  change ∑ k, ⟪M.traceVector F k,v⟫ • M.traceVector F k = v
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [traceVector,Sum.elim_inl,Sum.elim_inr,sum_ortho]
  exact (M.projections h v).symm
end SymmetricPair
end
end PolarHeat
