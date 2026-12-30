/-
Complexify real orthonormal modes with explicit evaluation and component formulas.
-/
import PolarHeat.PositiveKernel
import PolarHeat.DirichletMotion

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

abbrev Fiber (i : Rate E X) := EuclideanSpace ℂ (Fin (finrank ℝ (D.H i)))

def evaluation (x : X) : D.Fiber i :=
  WithLp.toLp 2 fun l => (D.j i (stdOrthonormalBasis ℝ (D.H i) l) x : ℂ)

def realPart (a : D.Fiber i) : D.H i :=
  (stdOrthonormalBasis ℝ (D.H i)).repr.symm (WithLp.toLp 2 fun l => (a l).re)

def imagPart (a : D.Fiber i) : D.H i :=
  (stdOrthonormalBasis ℝ (D.H i)).repr.symm (WithLp.toLp 2 fun l => (a l).im)

lemma parts (a : D.Fiber i) :
    ‖a‖^2 = ‖D.realPart i a‖^2 + ‖D.imagPart i a‖^2 := by
  simp only [realPart,imagPart,LinearIsometryEquiv.norm_map,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

lemma gram (x y : X) :
    Inner.inner ℂ (D.evaluation i x) (D.evaluation i y) = D.kernel i x y := by
  rw [D.coefficients,Complex.ofReal_sum,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  simp [evaluation,mul_comm]

lemma realPart_apply (a : D.Fiber i) (x : X) :
    (component (D.evaluation i) a x).re = D.j i (D.realPart i a) x := by
  let b := stdOrthonormalBasis ℝ (D.H i)
  rw [component,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.re_sum,
    ← b.sum_repr (D.realPart i a),map_sum,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp [evaluation,realPart,b,smul_eq_mul]

lemma imagPart_apply (a : D.Fiber i) (x : X) :
    (component (D.evaluation i) a x).im = D.j i (D.imagPart i a) x := by
  let b := stdOrthonormalBasis ℝ (D.H i)
  rw [component,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.im_sum,
    ← b.sum_repr (D.imagPart i a),map_sum,ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  simp [evaluation,imagPart,b,smul_eq_mul]

end Decomposition

end
end PolarHeat.Riemann.Modes
