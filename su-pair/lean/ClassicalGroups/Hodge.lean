/-
Preservation of the Pfaffian and the real form. Continuity removes the square-root ambiguity.
-/
import ClassicalGroups.WedgeAction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem pf_cont : Continuous pf := by
  have h (i : Fin 6) : Continuous (fun x => c x i) :=
    (PiLp.continuous_apply 2 _ i).comp basis.repr.continuous
  exact (((h 0).mul (h 3)).add ((h 1).mul (h 4))).add ((h 2).mul (h 5))

theorem pf_invariant (A : SU 4) (x : Space) : pf (action A x) = pf x := by
  letI := path_connected (by decide : 0 < 4)
  let f := fun B : SU 4 => pf (action B x)
  have h : Continuous f := pf_cont.comp (action_cont x)
  have hf : (Set.range f).Finite := by
    refine (Set.finite_singleton (-pf x) |>.insert (pf x)).subset ?_
    rintro _ ⟨B,rfl⟩
    have hB : B.val.det = 1 := B.property.2
    have he : f B ^ 2 = pf x ^ 2 := by
      unfold f
      rw [← pf_det,← pf_det,action_plane,Matrix.det_mul,Matrix.det_mul,
        Matrix.det_transpose,hB,mul_one,one_mul]
    exact eq_or_eq_neg_of_sq_eq_sq _ _ he
  have he := (isPreconnected_range h).isDiscrete_iff_subsingleton.mp hf.isDiscrete
    (Set.mem_range_self A) (Set.mem_range_self 1)
  simpa only [f,action_one] using he

theorem action_real (A : SU 4) : Respects T (action A) := by
  intro x
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y,rfl⟩ := (action A).surjective z
  rw [(action A).inner_map_map,pf_pair,pf_pair,← map_add,pf_invariant,pf_invariant,pf_invariant]
end
end HeatKernel.FirstFoot.Cover
