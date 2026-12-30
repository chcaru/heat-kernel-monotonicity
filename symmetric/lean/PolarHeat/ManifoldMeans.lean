/-
The zero manifold mode is constant and every positive mode has vanishing volume mean.
-/
import PolarHeat.ModeLipschitz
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
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable (i : Rate E X)

include D
theorem zero_part (a : Symmetric E X) (hi : i.1 = 0) (hf : f ∈ space E X i.1) (x y : X) :
    f x = f y := by
  have he : D.j i (D.project i f) = f := D.same i hf
  have hb (z : X) := D.law.pointwise (D.p i) (D.stable i) (Modes.part le_rfl) (D.project i f) z
  have ha := a.spatial (smooth hf.1) (B := 0) (fun z => by
    have h := hb z
    rw [he] at h
    apply Real.sqrt_le_iff.mpr
    exact ⟨le_rfl,h.trans (by rw [hi];simp)⟩) x y
  simpa only [zero_mul,abs_nonpos_iff,sub_eq_zero] using ha

theorem nonzero_mean (hi : i.1 ≠ 0) (hf : f ∈ space E X i.1) :
    (∫ x, f x ∂μ) = 0 := by
  apply mul_left_cancel₀ hi
  rw [mul_zero,← integral_const_mul]
  simp_rw [← hf.2]
  exact D.law.integral hf.1

end Decomposition

end
end PolarHeat.Riemann.Modes
