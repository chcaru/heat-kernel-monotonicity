/-
The finite-rank projection kernels in an intrinsic decomposition.
-/
import PolarHeat.IntrinsicDecomposition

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
lemma system (u : D.H i) : D.j i u ∈ space E X i.1 := (D.p i).mem u

lemma eigen (u : D.H i) (x : X) : -laplacian E (D.j i u) x = i.1 * D.j i u x :=
  (D.system i u).2 x

lemma symm (x y : X) : D.kernel i x y = D.kernel i y x := value_symm x y

lemma coefficients (x y : X) : D.kernel i x y =
    ∑ l, D.j i (stdOrthonormalBasis ℝ (D.H i) l) x *
      D.j i (stdOrthonormalBasis ℝ (D.H i) l) y := by
  let b := stdOrthonormalBasis ℝ (D.H i)
  unfold kernel
  rw [← b.sum_repr (value (D.j i) x),map_sum,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul,ContinuousMap.smul_apply,b.repr_apply_apply,real_inner_comm,value_apply]
    rfl

lemma joint : Continuous (fun z : X × X => D.kernel i z.1 z.2) := by
  simp_rw [D.coefficients]
  exact continuous_finsetSum _ fun _ _ => (Continuous.comp (ContinuousMap.continuous _) continuous_fst).mul
    (Continuous.comp (ContinuousMap.continuous _) continuous_snd)

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

include D in
lemma stable : Stable E (space E X i.1) := D.count.level i

variable [BorelSpace X]

lemma fixed (e : X ≃ᵢ X) (x y : X) : D.kernel i (e x) (e y) = D.kernel i x y :=
  (D.p i).gram (D.stable i) D.law.invariant e x y

variable [IsProbabilityMeasure μ]

lemma diag (x : X) : ‖value (D.j i) x‖ ^ 2 = D.size i :=
  diagonal D.law (D.p i) (D.stable i) x

lemma self (x : X) : D.kernel i x x = D.size i :=
  value_self D.law (D.p i) (D.stable i) x

lemma norm_value (x : X) : ‖value (D.j i) x‖ = Real.sqrt (D.size i) := by
  rw [← D.diag i x,Real.sqrt_sq (norm_nonneg (value (D.j i) x))]

lemma evaluate (u : D.H i) (x : X) :
    |D.j i u x| ≤ Real.sqrt (D.size i) * ‖u‖ := by
  rw [← value_apply,← D.norm_value i x]
  exact abs_real_inner_le_norm _ _

lemma kernel_bound (x y : X) : |D.kernel i x y| ≤ D.size i := by
  refine (D.evaluate _ _ _).trans_eq ?_
  rw [← D.norm_value i x,← sq,D.diag]

end Decomposition

end
end PolarHeat.Riemann.Modes
