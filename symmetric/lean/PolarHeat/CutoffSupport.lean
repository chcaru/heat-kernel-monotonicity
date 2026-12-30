/-
Smoothness of the two parts of the residual and vanishing away from their supports.
-/
import PolarHeat.CutoffEquation

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

variable {χ : E → ℝ} {n : ℕ}

namespace Normalized
variable (h : Normalized g)
include h

lemma spatial_derivative (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ℝ × E => fderiv ℝ (approx g n z.1) z.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun z : ℝ × E => approx g n z.1)) :=
    (h.approx_smooth n).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hh.fderiv contDiff_snd (by simp)

lemma raise_smooth (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun x => (g x).inverse (fderiv ℝ χ x)) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g x) :=
    (h.positive _).invertible.contDiffAt_map_inverse
  exact (hi.comp x h.smooth.contDiffAt).clm_apply (hc.fderiv_right (by simp)).contDiffAt

lemma laplace_smooth (hc : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (delta g χ) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    delta_smooth h.smooth.contDiffAt (h.positive y) hc.contDiffAt

theorem fringe_smooth (hc : ContDiff ℝ ∞ χ) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fringe g χ n)) := by
  have ha := h.approx_smooth n
  have hb := ((hc.fderiv_right (m := ∞) (by simp)).comp (contDiff_snd (E := ℝ))).clm_apply
    contDiff_snd
  exact (ha.mul hb).sub (contDiff_fst.mul ((ha.mul ((h.laplace_smooth hc).comp contDiff_snd)).add
    (contDiff_const.mul ((h.spatial_derivative n).clm_apply
      ((h.raise_smooth hc).comp contDiff_snd)))))

theorem cutoff_smooth (hc : ContDiff ℝ ∞ χ) (n : ℕ) (ht : 0 < t) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (cutoff g χ n)) (t,x) :=
  (hc.contDiffAt.comp _ contDiffAt_snd).mul ((leader_smooth ht x).mul (h.approx_smooth n).contDiffAt)

theorem defect_smooth (hc : ContDiff ℝ ∞ χ) (n : ℕ) (ht : 0 < t) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry (defectTerm g χ n)) (t,x) :=
  (leader_smooth ht x).mul (((h.fringe_smooth hc n).contDiffAt.div contDiffAt_fst ht.ne').sub
    (((contDiffAt_fst.pow n).mul (hc.contDiffAt.comp _ contDiffAt_snd)).mul
      ((h.laplace_smooth (h.coeff_smooth n)).contDiffAt.comp _ contDiffAt_snd)))

end Normalized

lemma fringe_vanish {c : ℝ} (he : χ =ᶠ[𝓝 x] fun _ => c) :
    fringe g χ n t x = 0 := by
  rw [fringe,he.fderiv_eq,delta_congr g he,delta_const]
  simp

lemma cutoff_off (he : χ =ᶠ[𝓝 x] fun _ => 0) :
    cutoff g χ n t x = 0 ∧ defectTerm g χ n t x = 0 := by
  rw [cutoff,defectTerm,fringe_vanish he,he.self_of_nhds]
  simp
end
end PolarHeat.Geometry
