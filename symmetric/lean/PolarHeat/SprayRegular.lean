/-
Smoothness of the acceleration and of the geodesic spray on a positive metric chart.
-/
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}


set_option backward.isDefEq.respectTransparency false in
lemma flip_smooth {X F H B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {L : X → F →L[ℝ] H →L[ℝ] B} {p : X}
    (h : ContDiffAt ℝ ∞ L p) : ContDiffAt ℝ ∞ (fun y => (L y).flip) p :=
  by
    let A : (F →L[ℝ] H →L[ℝ] B) →L[ℝ] (H →L[ℝ] F →L[ℝ] B) :=
      (ContinuousLinearMap.flipₗᵢ ℝ F H B).toContinuousLinearEquiv.toContinuousLinearMap
    have ha : ContDiff ℝ ∞ A := by fun_prop
    exact ha.contDiffAt.comp p h

omit [FiniteDimensional ℝ E] in
lemma correction_smooth (h : ContDiffAt ℝ ∞ g z.1) : ContDiffAt ℝ ∞ (correction g) z := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).comp z contDiffAt_fst
  exact (((flip_smooth ((flip_smooth hd).clm_apply contDiffAt_snd)).clm_apply
    contDiffAt_snd).const_smul (1/2:ℝ)).sub
      ((hd.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd)

set_option backward.isDefEq.respectTransparency false in
lemma acceleration_smooth (h : ContDiffAt ℝ ∞ g z.1) (p : Positive (g z.1)) :
    ContDiffAt ℝ ∞ (acceleration g) z :=
  by
    have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g z.1) := p.invertible.contDiffAt_map_inverse
    exact (hi.comp z (h.comp z contDiffAt_fst)).clm_apply (correction_smooth h)

lemma spray_smooth (h : ContDiffAt ℝ ∞ g z.1) (p : Positive (g z.1)) :
    ContDiffAt ℝ ∞ (spray g) z :=
  contDiffAt_snd.prodMk (acceleration_smooth h p)

end
end PolarHeat.Geometry
