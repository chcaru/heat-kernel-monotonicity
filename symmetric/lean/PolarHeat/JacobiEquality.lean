/-
A single lossless differential of the exponential already detects a commuting pair.
-/
import PolarHeat.JacobiNorm
import PolarHeat.CommuteFromLength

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Real Finset
variable [Fintype (M.Root F)]

lemma sinc_gap (x : ℝ) : 0 ≤ 1 - sinc x ^ 2 := by
  rw [sub_nonneg,← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)

theorem jacobi_loss (v : F) (w : T) :
    ‖w‖^2 - ‖M.jacobi h v w‖^2 =
      ∑ i : M.Root F, (1-sinc (π*⟪(M.roots h i).a,v⟫)^2) *
        ‖(M.joint i.val).starProjection w‖^2 := by
  rw [M.jacobi_norm]
  exact (M.frame h).loss w v

theorem jacobi_le (v : F) (w : T) : ‖M.jacobi h v w‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_nonneg,M.jacobi_loss]
  exact sum_nonneg fun _ _ => mul_nonneg (sinc_gap _) (sq_nonneg _)

theorem jacobi_preserved (v : F) (w : T) (he : ‖M.jacobi h v w‖ = ‖w‖) :
    Commute (M.P v) (M.P w) := by
  have hd := M.jacobi_loss h v w
  rw [he,sub_self] at hd
  conv => rhs; rw [M.projections h w,map_add,map_sum]
  apply Commute.add_right (h.abelian _ v.2 _ (F.starProjection_apply_mem w))
  apply Commute.sum_right
  intro j _
  let x := π*⟪(M.roots h j).a,v⟫
  by_cases hz : x = 0
  · exact M.root_commute h j ((M.joint j.1).starProjection_apply_mem _) v
      (by rw [← M.pairing]; exact hz)
  have hs : 0 < 1 - sinc x ^ 2 := by
    rw [sub_pos,← sq_abs]
    apply pow_lt_one₀ (abs_nonneg _) _ (by decide : 2 ≠ 0)
    rw [sinc_of_ne_zero hz,abs_div,div_lt_one (abs_pos.mpr hz)]
    exact abs_sin_lt_abs hz
  have ht := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (sinc_gap _) (sq_nonneg _))).mp hd.symm j (mem_univ _)
  have hu : (M.joint j.1).starProjection w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hs.ne'))
  rw [hu,map_zero]
  exact Commute.zero_right _

end SymmetricPair
end
end PolarHeat
