/-
There are nonidentity diagonal matrices arbitrarily close to the
identity whenever n is at least two. The statement uses the ordinary
topology, which is induced by the intrinsic distance as well.
-/
import SmallRanks.NoPlateaus

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians

variable {n : ℕ} {P : SU n → Prop}

theorem approach (hn : 2 ≤ n) (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ x : SU n, x ≠ 1 ∧ P x := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : j ≠ i := by simp [i,j]
  let u : Vec n := fun l => (if i=l then 1 else 0) - (if j=l then 1 else 0)
  have hz : ∑ l, u l = 0 := by simp [u,sum_sub_distrib]
  have hl : Tendsto (diagonalRay u hz) (𝓝[>] 0) (𝓝 1) := by
    rw [← diagonal_zero hz]
    exact (continuous_diagonal hz).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hp⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hl.eventually h)).exists
  refine ⟨_,?_,hp⟩
  intro he
  have hc : point (r • u) = (1:Mat n) := congrArg Subtype.val he
  have hd := congrArg (fun M : Mat n => M i i) hc
  have hv : phase r = phase 0 := by
    simp only [point,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Function.comp_apply,
      Pi.smul_apply,smul_eq_mul,u,if_neg hij,sub_zero] at hd
    simpa [phase] using hd
  obtain ⟨k,hk⟩ := same_phase.mp hv
  rw [zero_add] at hk
  have h0 : (0:ℝ) < k := hr.1.trans_eq hk
  have h1 : (k:ℝ) < 1 := hk.symm.trans_lt hr.2
  have hh : 0 < k := by exact_mod_cast h0
  have hh' : k < 1 := by exact_mod_cast h1
  omega

end
end HeatKernel.FirstFoot.SmallRanks
