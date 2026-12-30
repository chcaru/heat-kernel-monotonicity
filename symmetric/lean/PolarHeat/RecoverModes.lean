/-
Whenever the orthogonal projections are summable in uniform norm, they reconstruct the continuous function.
-/
import PolarHeat.InvariantParts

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

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

omit [μ.IsOpenPosMeasure] in
theorem part_continuous (i : Rate E X) :
    ∃ T : C(X,ℝ) →L[ℝ] C(X,ℝ), ∀ f, T f = D.part i f := by
  let d : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) :=
    { toFun := D.part i
      map_add' := by
        intro f g
        ext x
        simp only [D.part_eq,ContinuousMap.add_apply,mul_add]
        exact integral_add (Walk.int ((D.kernel i x).continuous.mul f.continuous) μ)
          (Walk.int ((D.kernel i x).continuous.mul g.continuous) μ)
      map_smul' := by
        intro c f
        ext x
        simp only [D.part_eq,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
        simp_rw [mul_left_comm (D.kernel i x _) c,integral_const_mul] }
  exact ⟨d.mkContinuous (D.size i) (D.part_bound i),fun _ => rfl⟩

theorem recover_parts [Nonempty X] (f : C(X,ℝ)) (hs : Summable (fun i => D.part i f)) :
    HasSum (fun i => D.part i f) f := by
  let g : C(X,ℝ) := ∑' i, D.part i f
  have he : f - g ∈ (⊥ : Submodule ℝ C(X,ℝ)) := by
    apply D.closed_parts _ (by rw [Submodule.bot_coe]; exact isClosed_singleton)
    intro i
    obtain ⟨T,ht⟩ := D.part_continuous i
    have hm (j) : D.part j f ∈ space E X j.1 := D.system j _
    rw [← ht,map_sub,show g = ∑' j, D.part j f from rfl,T.map_tsum hs,tsum_eq_single i]
    · rw [ht (D.part i f),D.same i (hm i),ht,sub_self]
      exact Submodule.zero_mem _
    intro j hj
    rw [ht,D.different i (hm j) (fun he => hj (Subtype.ext he.symm))]
  have hh : f = g := sub_eq_zero.mp he
  have hs' : HasSum (fun i => D.part i f) g := hs.hasSum
  rwa [← hh] at hs'

end Decomposition

end
end PolarHeat.Riemann.Modes
