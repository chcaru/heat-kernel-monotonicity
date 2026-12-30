/-
Dense spectral span and the Green identity from isometry-invariant integration.
-/
import PolarHeat.ModeSpace
import PolarHeat.RepresentativeDensity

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

structure Law (μ : Measure X) : Prop where
  invariant : Walk.Invariant μ
  symmetric : Nonempty (Symmetries X)
  joined : Joined X

variable (q : Law μ)
include q

theorem Law.restrict (h : Stable E W) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : FiniteDimensional ℝ H) (j : H →ₗ[ℝ] C(X,ℝ)), System μ W j ∧
      ∃ A : H →ₗ[ℝ] H, A.IsSymmetric ∧ ∀ u x, j (A u) x = -laplacian E (j u) x := by
  obtain ⟨S⟩ := q.symmetric
  obtain ⟨H,h₁,h₂,h₃,j,p⟩ := system_exists μ h.finite
  exact ⟨H,h₁,h₂,h₃,j,p,p.laplace h q.invariant S q.joined⟩

theorem Law.span (hf : f ∈ algebra E X) : f ∈ ⨆ r, space E X r := by
  obtain ⟨W,h,hf⟩ := hf
  obtain ⟨H,h₁,h₂,h₃,j,p,A,hA,ha⟩ := q.restrict h
  rw [← p.image] at hf
  obtain ⟨u,rfl⟩ := hf
  let b := hA.eigenvectorBasis rfl
  have hv (i) : j (b i) ∈ space E X (hA.eigenvalues rfl i) := by
    refine ⟨⟨W,h,p.mem _⟩,fun x => ?_⟩
    rw [← ha,show A (b i) = _ from hA.apply_eigenvectorBasis rfl i,map_smul]
    rfl
  rw [← b.sum_repr u,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hv i))

variable (E) in
theorem Law.dense [Nonempty X] :
    Dense ((⨆ r, space E X r : Submodule ℝ C(X,ℝ)) : Set C(X,ℝ)) :=
  (Modes.dense E X).mono (fun _ hf => q.span hf)

theorem Law.green (hf : f ∈ algebra E X) (hg : g ∈ algebra E X) :
    (∫ x, -laplacian E f x * g x ∂μ) = ∫ x, f x * -laplacian E g x ∂μ := by
  obtain ⟨U,hu,hf⟩ := hf
  obtain ⟨V,hv,hg⟩ := hg
  obtain ⟨H,h₁,h₂,h₃,j,p,A,hA,ha⟩ := q.restrict (hu.add hv)
  obtain ⟨u,rfl⟩ := (show f ∈ j.range by rw [p.image]; exact Submodule.mem_sup_left hf)
  obtain ⟨v,rfl⟩ := (show g ∈ j.range by rw [p.image]; exact Submodule.mem_sup_right hg)
  simp only [← ha,← p.dot]
  exact hA _ _

theorem Law.orthogonal (hf : f ∈ space E X r) (hg : g ∈ space E X s) (hrs : r ≠ s) :
    (∫ x, f x * g x ∂μ) = 0 := by
  have hh := q.green hf.1 hg.1
  simp only [hf.2,hg.2,mul_assoc,mul_left_comm (f _) s,integral_const_mul] at hh
  exact (mul_eq_zero.mp (show (r-s) * (∫ x, f x * g x ∂μ) = 0 by
    rw [sub_mul,sub_eq_zero]; exact hh)).resolve_left (sub_ne_zero.mpr hrs)

end
end PolarHeat.Riemann.Modes
