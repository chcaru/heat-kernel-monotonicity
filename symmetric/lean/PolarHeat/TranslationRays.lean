/-
Symmetries reverse exponential rays and translations act by parameter shifts.
-/
import PolarHeat.TranslationExponential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open NormedSpace

theorem advance (s t : ℝ) :
    R.shift h x (s • v) (R.Exp h x (t • v)) = R.Exp h x ((s+t) • v) := by
  rw [R.Exp_ray h,R.Exp_ray h,h.orbit_add (R.P_mem h x v)]
  rw [shift,map_smul]
  rfl

theorem back : R.s x (R.Exp h x v) = R.Exp h x (-v) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have he : SemiconjBy (R.S h x) (R.P h x v) (-R.P h x v) := by
    rw [SemiconjBy,neg_mul,R.P_anti]
  apply h.inj
  rw [← R.S_apply h,R.Exp_image h,R.Exp_image h,map_neg]
  exact (DFunLike.congr_fun he.exp_right.eq (b x)).trans (by
    rw [mul_apply_eq_comp,R.S_fix])

theorem reversal (s t : ℝ) :
    R.s (R.Exp h x (s • v)) (R.Exp h x (t • v)) = R.Exp h x ((2*s-t) • v) := by
  have he : R.shift h x (s • v) (R.s x (R.Exp h x ((t-s) • v))) =
      R.s (R.Exp h x (s • v)) (R.shift h x (s • v) (R.Exp h x ((t-s) • v))) :=
    R.metric.equivariant R.joined _ _ _
  rw [R.advance h x v s (t-s),show s+(t-s) = t by ring,R.back h,← neg_smul,
    R.advance,show s+ -(t-s) = 2*s-t by ring] at he
  exact he.symm

theorem along (s t : ℝ) :
    dist (R.Exp h x (s • v)) (R.Exp h x (t • v)) =
      dist x (R.Exp h x ((t-s) • v)) := by
  rw [← (R.shift h x (s • v)).dist_eq x,R.advance,show s + (t-s) = t by ring]
  rfl

end Reflections

end
end PolarHeat.Riemann
