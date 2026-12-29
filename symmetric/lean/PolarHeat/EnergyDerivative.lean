/-
The two components of the differential of kinetic energy are force and momentum.
-/
import PolarHeat.GeodesicFamily

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


omit [FiniteDimensional ℝ E]

lemma momentum_smooth (h : ContDiffAt ℝ ∞ g z.1) : ContDiffAt ℝ ∞ (momentum g) z :=
  (h.comp z contDiffAt_fst).clm_apply contDiffAt_snd

lemma energy_smooth (h : ContDiffAt ℝ ∞ g z.1) : ContDiffAt ℝ ∞ (energy g) z :=
  ((momentum_smooth h).clm_apply contDiffAt_snd).div_const 2

lemma momentum_d (h : ContDiffAt ℝ ∞ g z.1) (v : E × E) :
    fderiv ℝ (momentum g) z v = g z.1 v.2 + fderiv ℝ g z.1 v.1 z.2 := by
  have hm := (h.differentiableAt (by simp)).hasFDerivAt
  have hv := (hm.comp z (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).clm_apply
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  exact DFunLike.congr_fun hv.fderiv v

lemma energy_d (h : ContDiffAt ℝ ∞ g z.1) (v : E × E) :
    fderiv ℝ (energy g) z v =
      (momentum g z v.2 + fderiv ℝ (momentum g) z v z.2) / 2 := by
  have hm := ((momentum_smooth h).differentiableAt (by simp)).hasFDerivAt
  have ht := (hm.clm_apply (ContinuousLinearMap.snd ℝ E E).hasFDerivAt).const_smul (1/2:ℝ)
  rw [show energy g = (fun y => (1/2 : ℝ) • momentum g y y.2) by
    funext; simp only [energy,smul_eq_mul];ring]
  refine (DFunLike.congr_fun ht.fderiv v).trans ?_
  change (1/2:ℝ) * (momentum g z v.2 + fderiv ℝ (momentum g) z v z.2) = _
  ring

lemma energy_split (h : Regular g z.1) (v : E × E) :
    fderiv ℝ (energy g) z v = force g z v.1 + momentum g z v.2 := by
  rw [energy_d h.1,momentum_d h.1]
  change (g z.1 z.2 v.2 + (g z.1 v.2 z.2 + fderiv ℝ g z.1 v.1 z.2 z.2)) / 2 =
    (1/2:ℝ) * fderiv ℝ g z.1 v.1 z.2 z.2 + g z.1 z.2 v.2
  rw [h.2.symm v.2 z.2]
  ring

end
end PolarHeat.Geometry
