/-
The Dirichlet gradient bounds give continuity. No independent
smoothness assumption on the evaluation vectors is required.
-/
import PolarHeat.SmoothVectors
import PolarHeat.SpectralMotion

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open MeasureTheory Metric
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

open scoped ComplexConjugate

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {ev : X → E} {r : ℝ} {T : Translation X V}

lemma Dirichlet.continuous (d : Dirichlet μ ev r) : Continuous ev := by
  have h (a : E) : Continuous (component ev a) := by
    obtain ⟨g,-,hg,-⟩ := d.energy a
    apply continuous_iff_continuousAt.mpr
    intro y
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hg y 1 one_pos)
    simpa using! (((continuous_id.dist (continuous_const (y := y))).tendsto y).const_mul (g y+1))
  let B := stdOrthonormalBasis ℂ E
  have he : ev = fun y => ∑ i, conj (component ev (B i) y) • B i := by
    funext y
    conv_lhs => rw [← B.sum_repr (ev y)]
    simp only [OrthonormalBasis.repr_apply_apply,component,inner_conj_symm]
  rw [he]
  exact continuous_finsetSum _ fun i _ => ((h _).star).smul continuous_const

omit [FiniteDimensional ℝ V] [MeasurableSpace X] in
lemma Translation.Action.continuous (h : T.Action) (a : X) :
    Continuous fun x => T.move x a := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  refine ⟨ε,he,fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hu := T.speed (T.move x a) (y-x)
  rw [← h,sub_add_cancel] at hu
  exact hu.trans_lt hy

theorem Dirichlet.regular (d : Dirichlet μ ev r) (h : T.Action)
    (he : ∀ v y z, inner ℂ (ev (T.move v y)) (ev (T.move v z)) = inner ℂ (ev y) (ev z)) :
    T.Smooth ev := by
  choose U hu using fun v => gram_action (b := fun y => ev (T.move v y)) d.span (he v)
  have h0 (a : E) : U 0 a = a := by
    have hh : (U 0).toLinearEquiv.toLinearMap = LinearMap.id :=
      LinearMap.ext_on d.span (by rintro _ ⟨x,rfl⟩; exact (hu _ x).trans (by rw [T.origin]; rfl))
    exact LinearMap.congr_fun hh a
  have h1 (x v : V) (a : E) : U (x+v) a = U x (U v a) := by
    have hh : (U (x+v)).toLinearEquiv.toLinearMap =
        (U x).toLinearEquiv.toLinearMap.comp (U v).toLinearEquiv.toLinearMap := by
      apply LinearMap.ext_on d.span
      rintro _ ⟨y,rfl⟩
      change U (x+v) (ev y) = U x (U v (ev y))
      rw [hu,hu,hu,h x v y]
    exact LinearMap.congr_fun hh a
  intro y
  have hc := d.continuous.comp (h.continuous y)
  have hj (v) : U v (ev y) = ev (T.move v y) := hu v y
  simp only [← hj]
  apply UnitaryOrbit.regular U h1 _ (h0 _)
  simpa only [hj] using! hc
end
end PolarHeat
