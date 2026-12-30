/-
The mixed outer product intertwines the two representations.
-/
import PolarHeat.GrassmannMean

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Orbit
variable (p : Orbit V)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (q : Orbit Z)

def mixed : V →L[ℝ] Z := ∫ g, rankOne ℝ (q.f g) (p.f g) ∂probability

omit [FiniteDimensional ℝ V] in
theorem mixed_apply (v : V) : p.mixed q v = ∫ g, ⟪p.f g,v⟫ • q.f g ∂probability := by
  have hf : Continuous (fun g => rankOne ℝ (q.f g) (p.f g)) :=
    ((rankOne ℝ).continuous.comp q.cont).clm_apply p.cont
  unfold mixed
  rw [ContinuousLinearMap.integral_apply (integrable hf)]
  rfl

variable [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ V] in
theorem intertwine (g : SO) (v : V) : q.act g (p.mixed q v) = p.mixed q (p.act g v) := by
  have hc : Continuous (fun h => ⟪p.f h,v⟫ • q.f h) :=
    (p.cont.inner (𝕜 := ℝ) (continuous_const (y := v))).smul q.cont
  let L := (q.act g).toContinuousLinearMap
  rw [p.mixed_apply,p.mixed_apply,← left (fun h => ⟪p.f h,p.act g v⟫ • q.f h) g]
  refine (L.integral_comp_comm (integrable hc)).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  change q.act g (⟪p.f h,v⟫ • q.f h) = _
  simp only [map_smul, ← p.moves,← q.moves,p.preserve]

end Orbit

end
end PolarHeat.Grassmann
