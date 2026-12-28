/-
At the negative identity the Hessian is positive definite and the heat density strictly increases in time.
-/
import ClassicalGroups.PathCritical

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ} {P : M.El}

theorem bottom (he : M.G.extra = 0) :
    ∃ P : M.El, rep P = -1 ∧ ∀ t : ℝ, 0 < t → ∀ Q : M.El, M.Minimum t Q ↔ Q = P := by
  obtain ⟨P,hp,hm⟩ := M.realize 0 (Nat.zero_le _)
  have hd := (M.defining_dim hp).1
  rw [hm,he] at hd
  have hB : B P = 0 := by
    have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hd)
    exact ContinuousLinearMap.ext (fun x => DFunLike.congr_fun hz x)
  have hu : rep P = -1 := by rw [project_formula hp,hB]; simp
  refine ⟨P,hu,fun t ht Q => ?_⟩
  obtain ⟨R,hr,hm',h⟩ := M.minimum_orbit ht
  have hc := (M.conj_iff hr hp).mpr (hm'.trans hm.symm)
  rw [h]
  constructor
  · intro e
    obtain ⟨g,rfl⟩ := isConj_iff.mp (hc.symm.trans e)
    apply rep_injective
    rw [rep_mul,rep_mul,rep_inv,hu,mul_neg,mul_one,neg_mul,rep_right]
  · rintro rfl
    exact hc

theorem negative_id (hu : rep P = -1) : P * P = 1 ∧ B P = 0 := by
  constructor
  · apply rep_injective
    rw [rep_mul,hu,rep_one,neg_mul_neg,one_mul]
  · rw [B,blockOp,hu,star_neg,star_one,two_smul,← neg_add,neg_add_cancel,smul_zero]

theorem bottom_hessian (hu : rep P = -1) (ht : 0 < t) {X : Op E}
    (hx : X ∈ M.T.lie) (hne : X ≠ 0) :
    0 < along hx (along hx (M.heat t 1)) P := by
  obtain ⟨hp,hb⟩ := M.negative_id hu
  exact (M.normal_heat hp ht).positive hp hx (by rw [hb,sub_zero,one_mul,mul_one]) hne

theorem bottom_deriv (hu : rep P = -1) (ht : 0 < t) :
    0 < deriv (fun u => M.heat u 1 P) t := by
  obtain ⟨d,V,h⟩ := M.T.axes
  rw [(M.equation h ht 1 P).deriv,Axes.laplacian]
  have hn : Nonempty (Fin d) := by
    by_contra! hz
    have hh := congrArg tr h.square_sum
    rw [sum_of_isEmpty,map_zero,map_smul,tr_one,smul_eq_mul,M.dim,M.kind] at hh
    have hd : 1 < 2*M.r + M.G.extra := by have := M.rank_pos; omega
    have hd' : ((2*M.r + M.G.extra : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2*M.r + M.G.extra ≠ 0)
    have hu' := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hd')
    have ha : (1:ℝ) < ((2*M.r + M.G.extra : ℕ) : ℝ) := by exact_mod_cast hd
    have hr := congrArg Complex.re hu'
    split_ifs at hr <;> norm_num at hr ha <;> linarith
  exact sum_pos (fun i _ => M.bottom_hessian hu ht (h.tangent i) (by
    intro he
    have ho := h.orthogonal i i
    simp [he,traceForm] at ho)) univ_nonempty
theorem bottom_increases (hu : rep P = -1) :
    StrictMonoOn (fun u => M.heat u 1 P) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ ht =>
    (M.heat_time ht 1 P).continuousAt.continuousWithinAt)
    (fun _ h => M.bottom_deriv hu (interior_subset h))
end Model

end Polar
end
end HeatKernel.ClassicalGroups
