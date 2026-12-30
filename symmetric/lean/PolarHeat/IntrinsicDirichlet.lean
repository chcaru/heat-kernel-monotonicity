/-
The sharp complex Dirichlet identities for the volume-normalized intrinsic spectrum.
-/
import PolarHeat.ComplexModes
import PolarHeat.ComplexSlope
import PolarHeat.ModeEnergy

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ) (i : Rate E X)
open Module InnerProductSpace

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [μ.IsOpenPosMeasure] in
theorem norm_int (a : D.Fiber i) :
    Integrated (fun y => ‖component (D.evaluation i) a y‖ ^ 2) (‖a‖ ^ 2) μ := by
  let u := D.realPart i a
  let v := D.imagPart i a
  let f := D.j i u
  let g := D.j i v
  have hf : Integrable (fun y => f y * f y) μ := Walk.int (f.continuous.mul f.continuous) μ
  have hg : Integrable (fun y => g y * g y) μ := Walk.int (g.continuous.mul g.continuous) μ
  have he : (fun y => ‖component (D.evaluation i) a y‖^2) =
      fun y => f y * f y + g y * g y := by
    simp only [Complex.sq_norm,Complex.normSq_apply,D.realPart_apply,D.imagPart_apply]
    rfl
  rw [he]
  refine ⟨hf.add hg,?_⟩
  rw [integral_add hf hg,D.parts,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    (D.p i).dot,(D.p i).dot]

theorem dirichlet (s : Symmetric E X) : Dirichlet μ (D.evaluation i) i.1 where
  norm := D.norm_int i
  energy a := by
    let u := D.realPart i a
    let v := D.imagPart i a
    let f := D.j i u
    let g := D.j i v
    have hf := D.system i u
    have hg := D.system i v
    refine ⟨fun y => Real.sqrt (energy E f y + energy E g y),fun y => Real.sqrt_nonneg _,
      s.complex_slope (smooth hf.1) (smooth hg.1) (D.realPart_apply i a) (D.imagPart_apply i a),?_⟩
    have he : (fun y => Real.sqrt (energy E f y + energy E g y)^2) =
        fun y => energy E f y + energy E g y :=
      funext fun y => Real.sq_sqrt (add_nonneg (energy_nonneg E f y) (energy_nonneg E g y))
    rw [he]
    obtain ⟨h₁,h₂⟩ := D.law.dirichlet hf
    obtain ⟨h₃,h₄⟩ := D.law.dirichlet hg
    refine ⟨Walk.int (h₁.add h₃) μ,?_⟩
    unfold f g
    rw [integral_add (Walk.int h₁ μ) (Walk.int h₃ μ),h₂,h₄,← (D.p i).dot,
      ← (D.p i).dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,D.parts,mul_add]

end Decomposition

end
end PolarHeat.Riemann.Modes
