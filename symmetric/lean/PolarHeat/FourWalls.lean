/-
The five explicit walls act on the four reference covectors as claimed.
-/
import PolarHeat.FourActions

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


lemma Quad.action (h : Quad r u v w z) (hm : m ∈ panels (axes u v w z)) :
    Action m.linear u v w z := by
  rcases hm with rfl|rfl|⟨i,rfl⟩
  · change Action (Mirror.mk (-u) (-1)).linear u v w z
    refine Action.first (mirror_neg (c := -1) (by norm_num) (by simp)) ?_ ?_ ?_
    · exact mirror_fixes (by simp [h.uv])
    · exact mirror_fixes (by simp [h.uw])
    · exact mirror_fixes (by simp [h.uz])
  · change Action (Mirror.mk (v-w) 0).linear u v w z
    apply Action.middle
    · exact mirror_fixes (by simp [inner_sub_left,real_inner_comm u v,real_inner_comm u w,h.uv,h.uw])
    · exact mirror_swap one_ne_zero (by simp) (h.hv.trans h.hw.symm)
    · exact mirror_swap (c := -1) (by norm_num) (by simp) (h.hw.trans h.hv.symm)
    · exact mirror_fixes (by simp [inner_sub_left,h.vz,h.wz])
  fin_cases i
  · exact h.half rfl
  · change Action (Mirror.mk (v+w+z - (v+w - (2:ℝ) • z)) 0).linear u v w z
    rw [show v+w+z - (v+w - (2:ℝ) • z) = (3:ℝ) • z by module]
    apply Action.last
    · exact mirror_fixes (by simp [real_inner_smul_left,real_inner_comm u z,h.uz])
    · exact mirror_fixes (by simp [real_inner_smul_left,real_inner_comm v z,h.vz])
    · exact mirror_fixes (by simp [real_inner_smul_left,real_inner_comm w z,h.wz])
    · exact mirror_neg (c := 3) (by norm_num) rfl
  change Action (Mirror.mk (v+w - (2:ℝ) • z - (v-w)) 0).linear u v w z
  rw [show v+w - (2:ℝ) • z - (v-w) = (2:ℝ) • (w-z) by module]
  apply Action.endSwap
  · exact mirror_fixes (by
      simp [real_inner_smul_left,inner_sub_left,real_inner_comm u w,real_inner_comm u z,h.uw,h.uz])
  · exact mirror_fixes (by
      simp [real_inner_smul_left,inner_sub_left,real_inner_comm v w,real_inner_comm v z,h.vw,h.vz])
  · exact mirror_swap two_ne_zero rfl (h.hw.trans h.hz.symm)
  · exact mirror_swap (c := -2) (by norm_num)
      (by change (2:ℝ) • (w-z) = _; module) (h.hz.trans h.hw.symm)
end
end PolarHeat.PDE.Four
