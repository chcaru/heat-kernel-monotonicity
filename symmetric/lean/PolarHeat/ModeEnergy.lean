/-
The integrated Dirichlet identity and continuity of the squared gradient.
-/
import PolarHeat.DenseSpectrum
import PolarHeat.EnergyTrace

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

variable (q : Law μ)
include q

theorem Law.closed (hf : f ∈ algebra E X) :
    ∃ g : C(X,ℝ), g ∈ algebra E X ∧ ∀ x, g x = -laplacian E f x := by
  obtain ⟨W,h,hf⟩ := hf
  obtain ⟨H,h₁,h₂,h₃,j,p,A,_,ha⟩ := q.restrict h
  rw [← p.image] at hf
  obtain ⟨u,rfl⟩ := hf
  exact ⟨_,⟨_,h,p.mem _⟩,ha u⟩

theorem Law.integral (hf : f ∈ algebra E X) : ∫ x, -laplacian E f x ∂μ = 0 := by
  have hh := q.green hf (algebra E X).one_mem
  simp only [ContinuousMap.one_apply,mul_one,show ⇑(1 : C(X,ℝ)) = (fun _ => 1) from rfl,
    laplacian_const,neg_zero,mul_zero,integral_zero] at hh
  exact hh

theorem Law.dirichlet (hf : f ∈ space E X r) :
    Continuous (energy E f) ∧ (∫ x, energy E f x ∂μ) = r * ∫ x, f x * f x ∂μ := by
  obtain ⟨g,hg,he⟩ := q.closed ((algebra E X).mul_mem hf.1 hf.1)
  have h : energy E f = fun x => r * (f x * f x) - (1/2:ℝ) * g x := by
    funext x
    rw [he]
    change _ = r * _ - 1/2 * -laplacian E (fun y => f y * f y) x
    rw [laplacian_square (twice_smooth (smooth hf.1)),neg_eq_iff_eq_neg.mp (hf.2 x)]
    ring
  have hi : ∫ x, g x ∂μ = 0 := by
    simp_rw [he]
    exact q.integral ((algebra E X).mul_mem hf.1 hf.1)
  have hc : Integrable (fun x => f x * f x) μ := Walk.int (f.continuous.mul f.continuous) μ
  rw [h]
  refine ⟨by fun_prop,?_⟩
  rw [integral_sub (hc.const_mul _) (Walk.int g.continuous μ |>.const_mul _),
    integral_const_mul,integral_const_mul,hi,mul_zero,sub_zero]

end
end PolarHeat.Riemann.Modes
