/-
Rayleigh bound for every stable space below the cutoff.
-/
import PolarHeat.ModeCutoff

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {j : H →ₗ[ℝ] C(X,ℝ)}
    {B : ℝ} {A : H →ₗ[ℝ] H}

theorem Law.rayleigh (q : Law μ) (p : System μ W j) (h : Stable E W)
    (hw : W ≤ cutoff E X B) (hA : A.IsSymmetric)
    (ha : ∀ u x, j (A u) x = -laplacian E (j u) x) (u : H) : ⟪u,A u⟫ ≤ B * ‖u‖^2 := by
  let b := hA.eigenvectorBasis rfl
  let r := hA.eigenvalues rfl
  have he (i) : A (b i) = r i • b i := hA.apply_eigenvectorBasis rfl i
  have hr (i) : r i ≤ B := by
    have hv : j (b i) ∈ space E X (r i) := by
      refine ⟨⟨W,h,p.mem _⟩,fun x => ?_⟩
      rw [← ha,he,map_smul]
      rfl
    exact q.below hv (hw (p.mem _)) (fun eq => b.orthonormal.ne_zero i
      (p.injective (eq.trans (map_zero j).symm)))
  rw [← b.sum_inner_mul_inner u (A u),← b.sum_sq_inner_right u,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← hA (b i) u,he,real_inner_smul_left,real_inner_comm (b i) u]
  nlinarith [mul_le_mul_of_nonneg_right (hr i) (sq_nonneg ⟪b i,u⟫)]

end
end PolarHeat.Riemann.Modes
