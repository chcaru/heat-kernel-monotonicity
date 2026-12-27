/-
The cleared series is continuous through all walls. Its values
depend only on the eigenvalues, up to the sign of a permutation.
-/
import FirstFoot.WeylRecover
import FirstFoot.WeylExpansionPlain
import FirstFoot.WeylSymmetricCube

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def numerator (t : ℝ) (u : Vec n) := ∑ h : Fin n, series t u h.val

theorem numerator_eq (ht : 0 < t) (hu : ∑ i, u i = 0) :
    numerator t u = kernel t u * delta u := (kernel_clear ht hu).symm

theorem numerator_cont (ht : 0 < t) : Continuous (numerator t (n := n)) := by
  unfold numerator series
  refine continuous_finsetSum _ fun h _ => continuous_tsum ?_
    (weight_sum (n := n) ht h.val).norm ?_
  · intro m
    unfold wave oscillation
    fun_prop
  intro m x
  simp [wave_norm]

theorem numerator_phase {v : Vec n} (h : ∀ i, zeta (u i) = zeta (v i)) (t : ℝ) :
    numerator t u = numerator t v := by
  unfold numerator series
  refine sum_congr rfl fun l _ => tsum_congr fun m => ?_
  simp only [wave,← oscillation_zpow,h]

theorem delta_phase {v : Vec n} (h : ∀ i, zeta (u i) = zeta (v i)) :
    delta u = delta v := by
  simp only [delta,alternant,← oscillation_zpow,h]

theorem kernel_perm (hn : 0 < n) (ht : 0 < t) (hu : ∑ i, u i = 0)
    (p : Equiv.Perm (Fin n)) : kernel t (u ∘ p) = kernel t u := by
  have he : ∑ i, (u ∘ p) i = 0 := (Equiv.sum_comp p u).trans hu
  rw [heat_eq hn ht hu,heat_eq hn ht he,symmetric]

theorem zeta_phase (x : ℝ) : zeta x = Turns.phase x := by
  simp only [zeta,oscillation,freq,Turns.phase,Int.cast_one,mul_one,mul_comm _ (x:ℂ)]

theorem region_rep (b : Fin n) (hu : ∑ i, u i = 0) :
    ∃ v ∈ region b, ∀ i, zeta (v i) = zeta (u i) := by
  let x := fun i => Int.fract (u i)
  have hx : x ∈ box n :=
    ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩
  have he : ∑ i, x i = -((∑ i, ⌊u i⌋:ℤ):ℝ) := by
    simp only [x,Int.fract,sum_sub_distrib,hu,zero_sub,Int.cast_sum]
  refine ⟨chart b x,chart_mem hx,fun i => ?_⟩
  rw [zeta_phase,zeta_phase,Turns.same_phase,chart,he]
  split
  · refine ⟨(∑ j, ⌊u j⌋) - ⌊u i⌋,?_⟩
    simp only [x,Int.fract,Int.cast_sub]
    ring
  · exact ⟨-⌊u i⌋,by simp [x,Int.fract,sub_eq_add_neg]⟩

end
end HeatKernel.FirstFoot.Weyl
