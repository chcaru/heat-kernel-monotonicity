/-
The weighted flat integral is continuous and annihilates all nonzero polar modes.
-/
import PolarHeat.RadialOrthogonality
import PolarHeat.OrthogonalCoefficient

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

variable {X : Type} [MetricSpace X] [CompactSpace X]

omit [FiniteDimensional ℝ V] in
theorem Average.transport (b : Average L μ K) (R : ι → Factor V) (n : ι → ℕ)
    {c : V → X} (hc : Continuous c) :
    ∃ T : C(X,ℝ) →L[ℝ] ℝ, ∀ f, T f = ∫ v, jac R n v * f (c v) ∂μ := by
  have hj := (jac_limited R n).1
  have hi (f : C(X,ℝ)) := b.integrable (hj.mul (f.continuous.comp hc))
  let t : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v, jac R n v * f (c v) ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply,mul_add]
        exact integral_add (hi f) (hi g)
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm (jac R n _) a,integral_const_mul] }
  have hu (f : C(X,ℝ)) : ‖t f‖ ≤ (∫ v, jac R n v ∂μ) * ‖f‖ := by
    change ‖∫ v, jac R n v * f (c v) ∂μ‖ ≤ _
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hi f).norm ((b.integrable hj).mul_const _) ?_)
    intro v
    simp only [norm_mul,Real.norm_of_nonneg (jac_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (jac_nonneg ..)
  exact ⟨t.mkContinuous _ hu,fun f => rfl⟩

omit [MeasurableSpace V] [BorelSpace V] in
lemma RadialEigen.unit (R : ι → Factor V) (L : Submodule ℤ V) :
    RadialEigen R L 0 (fun _ => 1) := by
  refine ⟨contDiff_const,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => ?_⟩
  simp [radialOp,second]

lemma Average.vanish (b : Average L μ K) (p : CentralForm R L) (hn : Natural R n)
    (hf : RadialEigen R L t f) (ht : t ≠ 0) :
    (∫ v, jac R n v * f v ∂μ) = 0 := by
  simpa using b.eigen_integral p hn hf (RadialEigen.unit R L) ht
end
end PolarHeat.Harmonic
