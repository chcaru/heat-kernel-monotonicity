/-
A uniform bound permits the collision limit inside each spectral
sum. In each sector all terms have the same centering phase.
-/
import FirstFoot.WeylSeparate
import FirstFoot.WeylMajorant

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def shifted (u : Vec n) (m : Fin n → ℤ) (e : ℝ) :=
  oscillation (-(∑ i, m i)) (offset u e) * (separated e u m).det

theorem shifted_limit (u : Vec n) (m : Fin n → ℤ) :
    Tendsto (shifted u m) (𝓝[≠] 0) (𝓝 (jets u m).det) := by
  have hc : Continuous (fun e => oscillation (-(∑ i, m i)) (offset u e)) := by
    unfold offset oscillation
    fun_prop
  have he := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hz : offset u 0 = 0 := by simp [offset]
  rw [hz,osc_zero] at he
  simpa only [one_mul] using! he.mul (separated_limit u m)

def divided (t : ℝ) (u : Vec n) (h : ℤ) (e : ℝ) :=
  ∑' m : Fiber n h, weight t m.val * shifted u m.val e

theorem divided_limit (ht : 0 < t) (hu : ∑ i, u i = 0) (h : ℤ) :
    Tendsto (divided t u h) (𝓝[≠] 0)
      (𝓝 (sector t u h * (jets u (staircase n)).det)) := by
  rw [sector,← tsum_mul_right]
  refine tendsto_tsum_of_dominated_convergence (majorant_sum ht u h) ?_ ?_
  · intro m
    have he : summand t u m.val = weight t m.val * character u m.val := by
      unfold summand weight; ring
    rw [he,mul_assoc,character_ratio hu,div_mul_cancel₀ _ (denominator_ne hu)]
    exact (shifted_limit u m.val).const_mul _
  · exact Eventually.of_forall fun e m => by
      rw [shifted,mul_left_comm,norm_mul,norm_osc,one_mul]
      exact separated_bound _ _ _ _

theorem divided_exact (hn : 0 < n) (hu : ∑ i, u i = 0) (t : ℝ) (h : ℤ) (e : ℝ) :
    sector t (slide u e) h * delta (slide u e) = (e:ℂ)^totalOrder u * divided t u h e := by
  rw [sector,← tsum_mul_right,divided,← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have he : summand t (slide u e) m.val = weight t m.val * character (slide u e) m.val := by
    unfold summand weight; ring
  rw [he,mul_assoc,character_clear (slide_sum hn hu e),slide_det,shifted,mul_left_comm]

end
end HeatKernel.FirstFoot.Weyl
