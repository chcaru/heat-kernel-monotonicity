/-
Volume-normalized evaluation vectors and invariance of the reproducing kernel.
-/
import PolarHeat.ModeSystem
import PolarHeat.PairAlternative
import PolarHeat.HomogeneousLaw

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [MeasurableSpace X] {μ : Measure X}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {j : H →ₗ[ℝ] C(X,ℝ)}

open InnerProductSpace

def value (j : H →ₗ[ℝ] C(X,ℝ)) (x : X) : H :=
  (toDual ℝ H).symm (LinearMap.toContinuousLinearMap
    (show H →ₗ[ℝ] ℝ from ⟨⟨fun u => j u x, fun u v => by rw [map_add]; rfl⟩,
      fun a u => by change j (a • u) x = a • j u x; rw [map_smul]; rfl⟩))

omit [MeasurableSpace X] in
lemma value_apply (x : X) (u : H) : ⟪value j x,u⟫ = j u x := toDual_symm_apply

omit [MeasurableSpace X] in
lemma value_symm (x y : X) : j (value j x) y = j (value j y) x := by
  rw [← value_apply,real_inner_comm,value_apply]

namespace System
variable (p : System μ W j)
include p

omit [FiniteDimensional ℝ H] in
lemma injective : Function.Injective j := by
  refine (injective_iff_map_eq_zero j).mpr ?_
  intro u hu
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [p.dot,hu]
  simp

omit [FiniteDimensional ℝ H] in
lemma mem (u : H) : j u ∈ W := p.image ▸ LinearMap.mem_range_self j u

lemma reproduce (x : X) (hf : f ∈ W) :
    ∫ y, j (value j x) y * f y ∂μ = f x := by
  rw [← p.image] at hf
  obtain ⟨v,rfl⟩ := hf
  rw [← p.dot,value_apply]

lemma gram [BorelSpace X] (h : Stable E W) (hμ : Walk.Invariant μ) :
    Bridge.EquivariantPair (fun x y => j (value j x) y) := by
  intro e x y
  let k (x : X) := j (value j x)
  have ha := p.reproduce (e x) (h.invariant e.symm _ (p.mem (value j y)))
  have hb := p.reproduce y (h.invariant e _ (p.mem (value j (e x))))
  change (∫ z, k (e x) z * k y (e.symm z) ∂μ) = k y (e.symm (e x)) at ha
  rw [← (hμ e).integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    e.symm_apply_apply] at ha
  simp only [e.symm_apply_apply] at ha
  change (∫ z, k y z * k (e x) (e z) ∂μ) = k (e x) (e y) at hb
  refine hb.symm.trans (Eq.trans ?_ (ha.trans (value_symm y x)))
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

end System

end
end PolarHeat.Riemann.Modes
