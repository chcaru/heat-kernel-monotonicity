/-
Differentiating moving symmetries realizes tangent vectors by odd infinitesimal isometries.
-/
import PolarHeat.PointMatrices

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

def J (x : X) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] (H →L[ℝ] H) :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H →L[ℝ] H) (R.S h) x

/-- Infinitesimal translation along a prescribed tangent vector. -/
def P (x : X) : TangentSpace 𝓘(ℝ,E) x →L[ℝ] (H →L[ℝ] H) :=
  (2:ℝ)⁻¹ • (((ContinuousLinearMap.mul ℝ _).flip (R.S h x)).comp (R.J h x))

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

theorem P_mem : R.P h x v ∈ h.algebra := by
  obtain ⟨c,hc⟩ := arc_exists x v
  have hd : HasDerivAt (fun t => R.S h (c t)) (R.J h x v) 0 := hc.test (R.S_smooth h)
  refine h.algebra.smul_mem (2:ℝ)⁻¹ (h.arc ?_ (hd.mul_const (R.S h x)) ?_)
  · rw [hc.start,R.involutive]
  · exact fun t => h.mul_mem (R.S_mem h _) (R.S_mem h _)

theorem J_anti : R.J h x v * R.S h x + R.S h x * R.J h x v = 0 := by
  obtain ⟨c,hc⟩ := arc_exists x v
  have hd : HasDerivAt (fun t => R.S h (c t)) (R.J h x v) 0 := hc.test (R.S_smooth h)
  have ht := hd.mul hd
  simp only [Pi.mul_def,R.involutive,hc.start] at ht
  exact ht.unique (hasDerivAt_const _ _)

theorem J_action : R.J h x v (b x) = (2:ℝ) • D (b := b) x v := by
  obtain ⟨c,hc⟩ := arc_exists x v
  have hd : HasDerivAt (fun t => R.S h (c t)) (R.J h x v) 0 := hc.test (R.S_smooth h)
  have hb : HasDerivAt (fun t => b (c t)) (D (b := b) x v) 0 := hc.test h.smooth
  have ht := hd.clm_apply hb
  simp only [R.S_fix,hc.start,R.S_neg] at ht
  rw [two_smul]
  exact sub_eq_iff_eq_add.mp (by rw [sub_eq_add_neg]; exact ht.unique hb)

theorem P_action : R.P h x v (b x) = D (b := b) x v := by
  change (2:ℝ)⁻¹ • R.J h x v (R.S h x (b x)) = _
  rw [R.S_fix,R.J_action,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem P_anti : R.S h x * R.P h x v = -(R.P h x v * R.S h x) := by
  change R.S h x * ((2:ℝ)⁻¹ • (R.J h x v * R.S h x)) =
    -((2:ℝ)⁻¹ • (R.J h x v * R.S h x) * R.S h x)
  rw [mul_smul_comm,smul_mul_assoc,← mul_assoc,
    eq_neg_of_add_eq_zero_right (R.J_anti h x v),neg_mul,smul_neg]

theorem P_injective : Function.Injective (R.P h x) := by
  intro v w hw
  apply h.D_inj x
  rw [← R.P_action h x v,← R.P_action h x w,hw]

end Reflections

end
end PolarHeat.Riemann
