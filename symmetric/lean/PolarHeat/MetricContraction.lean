/-
The metric trace and the coordinate Laplacian without choosing a local frame.
-/
import PolarHeat.HessianChange

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

def pair (G B : Form E) : ℝ :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, B (e i) (G.inverse (innerSL ℝ (e i)))

theorem Resolves.inverse (ha : Resolves G a) (hG : Positive G) (L : E →L[ℝ] ℝ) :
    G.inverse L = gradient a L :=
  hG.invertible.inverse_apply_eq.mpr (by ext w;exact (ha.grad L w).symm)

theorem Resolves.pair (ha : Resolves G a) (hG : Positive G) (B : Form E) :
    Geometry.pair G B = ∑ i, B (a i) (a i) := by
  simp only [Geometry.pair,ha.inverse hG,gradient,map_sum,map_smul,smul_eq_mul,
    innerSL_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.flip_apply] using
    congrArg (B.flip (a i)) ((stdOrthonormalBasis ℝ E).sum_repr' (a i))

def cov (g : E → Form E) (f : E → ℝ) (x : E) : Form E :=
  fderiv ℝ (fderiv ℝ f) x - contracted (fderiv ℝ g x) ((g x).inverse (fderiv ℝ f x))

def delta (g : E → Form E) (f : E → ℝ) (x : E) := pair (g x) (cov g f x)

theorem Resolves.delta (ha : Resolves (g x) a) (hp : Positive (g x)) (f : E → ℝ) :
    Geometry.delta g f x = ∑ i, hess g a f x (a i) (a i) := by
  rw [Geometry.delta,ha.pair hp,cov,ha.inverse hp];rfl

omit [FiniteDimensional ℝ E] in
lemma cov_apply (f : E → ℝ) (x v w : E) :
    cov g f x v w = second f x v w -
      (fderiv ℝ g x v w ((g x).inverse (fderiv ℝ f x)) -
       (1/2:ℝ) * fderiv ℝ g x ((g x).inverse (fderiv ℝ f x)) v w) := rfl
end
end PolarHeat.Geometry
