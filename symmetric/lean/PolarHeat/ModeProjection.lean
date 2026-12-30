/-
Volume pairing against all continuous data and the bound for the projected vector.
-/
import PolarHeat.Eigenprojector

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] {μ : Measure X}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ) (i : Rate E X)
open Module InnerProductSpace

variable [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ]

def project (f : C(X,ℝ)) : D.H i :=
  (toDual ℝ (D.H i)).symm (LinearMap.toContinuousLinearMap
    { toFun := fun u => ∫ x, D.j i u x * f x ∂μ
      map_add' := by
        intro u v
        simp only [map_add,ContinuousMap.add_apply,add_mul]
        exact integral_add (Walk.int ((D.j i u).continuous.mul f.continuous) μ)
          (Walk.int ((D.j i v).continuous.mul f.continuous) μ)
      map_smul' := by
        intro a v
        simp only [map_smul,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_assoc,integral_const_mul] })

lemma pairing (f : C(X,ℝ)) (u : D.H i) :
    ⟪D.project i f,u⟫ = ∫ x, D.j i u x * f x ∂μ := toDual_symm_apply

def part (f : C(X,ℝ)) := D.j i (D.project i f)

lemma part_eq (f : C(X,ℝ)) (x : X) : D.part i f x = ∫ y, D.kernel i x y * f y ∂μ := by
  rw [part,← value_apply,real_inner_comm,D.pairing]
  rfl

lemma project_norm (f : C(X,ℝ)) : ‖D.project i f‖ ≤ ‖f‖ := by
  let u := D.project i f
  let g := D.j i u
  let lift := (ContinuousMap.toLp 2 μ ℝ : C(X,ℝ) →L[ℝ] Lp ℝ 2 μ)
  have hg : ‖lift g‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,(D.p i).dot]
    exact l2_pair μ _ _
  have hf : ‖lift f‖ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq]
    refine (l2_pair μ f f).le.trans ?_
    refine (integral_mono (Walk.int (f.continuous.mul f.continuous) μ)
      (integrable_const (‖f‖^2)) (fun x => ?_)).trans_eq (by simp)
    simpa [← sq,Real.norm_eq_abs] using
      (pow_le_pow_left₀ (norm_nonneg (f x)) (f.norm_coe_le_norm x) 2)
  by_cases hu : 0 = ‖u‖
  · change ‖u‖ ≤ _
    rw [← hu]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) hu)
  rw [show u = D.project i f from rfl,← sq,← real_inner_self_eq_norm_sq,D.pairing,← l2_pair]
  exact (real_inner_le_norm _ _).trans (mul_le_mul hg.le hf (norm_nonneg _) (norm_nonneg _))

end Decomposition

end
end PolarHeat.Riemann.Modes
