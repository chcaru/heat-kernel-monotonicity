/-
Finite matrix coefficients separate points and are uniformly dense.
-/
import PolarHeat.InvariantSpaces

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [CompactSpace X]

open Representation

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {b : X → H}

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ H] in
def coeff (h : Full E b) : (H →L[ℝ] ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun a := ⟨a ∘ b,a.continuous.comp h.smooth.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem coefficients (h : Full E b) : Stable E (coeff h).range where
  finite := Submodule.fg_iff_finiteDimensional _ |>.mpr (by infer_instance)
  smooth := by
    rintro f ⟨a,rfl⟩
    exact (contMDiff_iff_contDiff.mpr a.contDiff).comp h.smooth
  invariant := by
    rintro e f ⟨a,rfl⟩
    obtain ⟨U,hU⟩ := h.equiv e
    refine ⟨a.comp U.toContinuousLinearEquiv.toContinuousLinearMap,?_⟩
    ext x
    change a (U (b x)) = a (b (e x))
    rw [hU]

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem separates (h : Full E b) : (algebra E X).SeparatesPoints := by
  intro x y hxy
  let a := innerSL ℝ (b x - b y)
  refine ⟨_,⟨coeff h a,⟨_,coefficients h,⟨a,rfl⟩⟩,rfl⟩,?_⟩
  intro he
  change a (b x) = a (b y) at he
  have hz : a (b x - b y) = 0 := by rw [map_sub,he,sub_self]
  exact hxy (h.inj (sub_eq_zero.mp (inner_self_eq_zero.mp hz)))

variable (E X) [Nonempty X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem dense : Dense (algebra E X : Set C(X,ℝ)) := by
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := orthogonal_model E X
  have hd := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (algebra E X) (separates h)
  intro f
  change f ∈ (algebra E X).topologicalClosure
  rw [hd]
  trivial

end
end PolarHeat.Riemann.Modes
